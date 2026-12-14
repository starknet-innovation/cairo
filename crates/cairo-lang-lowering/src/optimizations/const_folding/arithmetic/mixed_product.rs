//! Reuse decompositions and fuse carries across a four-word product.
//! Require the exact data flow, including all inputs, the order of
//! quotient and residue words, construction of carries and final result.
use cairo_lang_semantic::corelib::{CorelibSemantic, bounded_int_ty};
use cairo_lang_semantic::helper::ModuleHelper;
use cairo_lang_semantic::items::functions::GenericFunctionId;
use num_bigint::BigInt;
use salsa::Database;

use super::{Emitter, Operation, RADIX, Term, shape};
use crate::ids::{FunctionId, FunctionLongId, SemanticFunctionIdEx};
use crate::optimizations::validate::validate;
use crate::{
    BlockEnd, BlockId, Lowered, Statement, StatementStructConstruct, StatementStructDestructure,
    VarUsage, VariableId,
};

/// Consume the source operations linearly. Never skip an instruction
/// on account of its result being unused.
struct Source<'a, 'db> {
    db: &'db dyn Database,
    statements: std::slice::Iter<'a, Statement<'db>>,
}

impl<'db> Source<'_, 'db> {
    fn pair(&mut self, id: VariableId) -> Option<[VariableId; 2]> {
        let Statement::StructDestructure(s) = self.statements.next()? else { return None };
        if s.input.var_id != id {
            return None;
        }
        s.outputs.as_slice().try_into().ok()
    }

    fn call(&mut self, op: FunctionId<'db>, args: [VariableId; 2]) -> Option<VariableId> {
        let Statement::Call(call) = self.statements.next()? else { return None };
        if call.function != op {
            return None;
        }
        shape::result(call, &args)
    }

    fn unpack(
        &mut self,
        op: FunctionId<'db>,
        x: VariableId,
        y: VariableId,
    ) -> Option<[VariableId; 2]> {
        let both = self.call(op, [x, y])?;
        self.pair(both)
    }

    fn bounded(&mut self, op: GenericFunctionId<'db>, args: &[VariableId]) -> Option<VariableId> {
        let Statement::Call(call) = self.statements.next()? else { return None };
        let FunctionLongId::Semantic(id) = call.function.long(self.db) else { return None };
        if id.get_concrete(self.db).generic_function != op {
            return None;
        }
        shape::result(call, args)
    }

    fn matches(&mut self, inputs: [VariableId; 2], output: VariableId) -> Option<FunctionId<'db>> {
        let [a, b] = self.pair(inputs[0])?;
        let [u, v] = self.pair(inputs[1])?;
        let db = self.db;
        let integer = ModuleHelper::core(db).submodule("integer");
        let mul = integer.function_id("u128_wide_mul", vec![]).lowered(db);
        let add = integer.function_id("u128_add_with_bounded_int_carry", vec![]).lowered(db);
        let wrap = integer.function_id("u128_wrapping_add", vec![]).lowered(db);
        let bounded = ModuleHelper::core(db).submodule("internal").submodule("bounded_int");
        let sum = bounded.generic_function_id("bounded_int_add");
        let cast = bounded.generic_function_id("upcast");

        let [au, word0] = self.unpack(mul, a, u)?;
        let [av, av_low] = self.unpack(mul, a, v)?;
        let [first, c0] = self.unpack(add, au, av_low)?;
        let [bu, bu_low] = self.unpack(mul, b, u)?;
        let [word1, c1] = self.unpack(add, first, bu_low)?;
        let [second, d0] = self.unpack(add, av, bu)?;
        let [bv, bv_low] = self.unpack(mul, b, v)?;
        let [third, d1] = self.unpack(add, second, bv_low)?;
        let c = self.bounded(sum, &[c0, c1])?;
        let c = self.bounded(cast, &[c])?;
        let [word2, d2] = self.unpack(add, third, c)?;
        let d = self.bounded(sum, &[d0, d1])?;
        let d = self.bounded(sum, &[d, d2])?;
        let d = self.bounded(cast, &[d])?;
        let word3 = self.call(wrap, [bv, d])?;
        let Statement::StructConstruct(pack) = self.statements.next()? else { return None };
        (pack.output == output
            && pack.inputs.iter().map(|v| v.var_id).eq([word0, word1, word2, word3])
            && self.statements.next().is_none())
        .then_some(wrap)
    }
}

pub(super) fn product<'db>(db: &'db dyn Database, lowered: &Lowered<'db>) -> Option<Lowered<'db>> {
    let [root] = lowered.blocks.get() else { return None };
    let BlockEnd::Return(outputs, location) = &root.end else { return None };
    let [output] = outputs.as_slice() else { return None };
    let inputs: [VariableId; 2] = lowered.parameters.as_slice().try_into().ok()?;
    if root.statements.len() < 20
        || inputs.iter().any(|v| lowered.variables[*v].ty != db.core_info().u256)
    {
        return None;
    }
    let wrap = Source { db, statements: root.statements.iter() }.matches(inputs, output.var_id)?;
    let mut copy = lowered.clone();
    copy.blocks[BlockId(0)].statements.clear();
    let mut e = Emitter { db, lowered: &mut copy, block: BlockId(0), location: *location };
    e.multiply(inputs, output.var_id, wrap)?;
    validate(&copy).ok()?;
    Some(copy)
}

struct Column<'db> {
    low: Term<'db>,
    high: Term<'db>,
}

impl<'db> Emitter<'db, '_> {
    /// Separate each full-width input into its existing u128 words.
    fn words(&mut self, input: VariableId) -> [Term<'db>; 2] {
        let limb = self.db.core_info().u128;
        let values = [self.fresh(limb), self.fresh(limb)];
        self.lowered.blocks[self.block].statements.push(Statement::StructDestructure(
            StatementStructDestructure {
                input: VarUsage { var_id: input, location: self.location },
                outputs: values.map(|v| v.var_id).to_vec(),
            },
        ));
        values.map(|value| Term { value, lo: 0.into(), hi: u128::MAX.into() })
    }

    /// The high half of each outer column is one product. The middle
    /// column sums two, so use 2K there to keep the quotient below R.
    /// Divider R is itself just outside u128, with a u128 remainder.
    fn extract(&mut self, x: Term<'db>, shift: u32) -> Option<(Term<'db>, Term<'db>)> {
        if !matches!(shift, 64 | 65 | 128)
            || x.lo != BigInt::from(0)
            || x.hi.bits() > 194
            || (&x.hi >> shift).bits() > 128
        {
            return None;
        }
        let d = BigInt::from(1) << shift;
        let ty = bounded_int_ty(self.db, d.clone(), d.clone());
        let nz = self.big_constant(d.clone(), true);
        let q = self.term(0.into(), x.hi >> shift);
        let r = self.term(0.into(), d - 1);
        self.div_rem(x.value, ty, nz.value, q, r)
    }

    fn partial(&mut self, hi: &Term<'db>, lo: &Term<'db>, y: &Term<'db>) -> Option<Column<'db>> {
        Some(Column {
            low: self.binary(Operation::Mul, lo.clone(), y.clone())?,
            high: self.binary(Operation::Mul, hi.clone(), y.clone())?,
        })
    }

    /// For m = 1 or 2, first write high = m·K·q + t.
    /// Then low + carry + K·t = R·c + word.
    /// Thus low + K·high + carry = R·(m·q + c) + word.
    /// Leave the carry components separate until the final narrowing.
    fn column(
        &mut self,
        terms: Column<'db>,
        carry: Option<Term<'db>>,
        middle: bool,
    ) -> Option<(VarUsage<'db>, Term<'db>, Term<'db>)> {
        let (q, t) = self.extract(terms.high, if middle { 65 } else { 64 })?;
        let shifted = self.constant(RADIX, false);
        let contribution = self.binary(Operation::Mul, t, shifted)?;
        let mut value = self.binary(Operation::Add, terms.low, contribution)?;
        if let Some(carry) = carry {
            value = self.binary(Operation::Add, value, carry)?;
        }
        let (c, limb) = self.extract(value, 128)?;
        let q = if middle { self.binary(Operation::Add, q.clone(), q)? } else { q };
        Some((self.extend(limb, self.db.core_info().u128), q, c))
    }

    fn multiply(
        &mut self,
        [x, y]: [VariableId; 2],
        output: VariableId,
        wrap: FunctionId<'db>,
    ) -> Option<()> {
        let [a, b] = self.words(x);
        let [u, v] = self.words(y);
        let (a1, a0) = self.divide(a, RADIX)?;
        let (b1, b0) = self.divide(b, RADIX)?;

        let first = self.partial(&a1, &a0, &u)?;
        let (word0, q, c) = self.column(first, None, false)?;
        let carry = self.binary(Operation::Add, q, c)?;

        let left = self.partial(&a1, &a0, &v)?;
        let right = self.partial(&b1, &b0, &u)?;
        let middle = Column {
            low: self.binary(Operation::Add, left.low, right.low)?,
            high: self.binary(Operation::Add, left.high, right.high)?,
        };
        let (word1, q, c) = self.column(middle, Some(carry), true)?;
        // This carry may exceed R, so preserve the exact bounded type.
        let carry = self.binary(Operation::Add, q, c)?;

        let last = self.partial(&b1, &b0, &v)?;
        let (word2, q, c) = self.column(last, Some(carry), false)?;
        // The independent endpoint sum reaches R. The exact final
        // carry is below R since x·y < R^4. Retain the original wrap.
        let ty = self.db.core_info().u128;
        let q = self.extend(q, ty);
        let c = self.extend(c, ty);
        let word3 = self.fresh(ty);
        self.call(wrap, vec![q, c], vec![word3.var_id]);
        self.lowered.blocks[self.block].statements.push(Statement::StructConstruct(
            StatementStructConstruct { inputs: vec![word0, word1, word2, word3], output },
        ));
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::LoweringStage;
    use crate::db::LoweringGroup;
    use crate::reorganize_blocks::reorganize_blocks;
    use crate::test_utils::{LoweringDatabaseForTesting, formatted_lowered};

    #[test]
    fn mixed_radix() {
        let db = &LoweringDatabaseForTesting::default();
        let f = ModuleHelper::core(db)
            .submodule("integer")
            .function_id("u256_wide_mul", vec![])
            .lowered(db);
        let id = f.body(db).unwrap().unwrap();
        let mut source = db.lowered_body(id, LoweringStage::PreOptimizations).unwrap().clone();
        reorganize_blocks(&mut source);
        let lowered = product(db, &source).unwrap();
        let text = formatted_lowered(db, Some(&lowered));
        assert_eq!(text.matches("bounded_int_div_rem").count(), 8);
        assert!(!text.contains("u128_wide_mul"));
        let statements = &source.blocks[BlockId(0)].statements;
        // A dropped carry, swapped limb, duplicated high product or
        // additional operation invalidates the entire region.
        for i in 0..statements.len() {
            let mut test = source.clone();
            let s = &mut test.blocks[BlockId(0)].statements;
            s.remove(i);
            assert!(product(db, &test).is_none());
            let mut test = source.clone();
            let s = &mut test.blocks[BlockId(0)].statements;
            s.insert(i, statements[i].clone());
            assert!(product(db, &test).is_none());
            let mut test = source.clone();
            match &mut test.blocks[BlockId(0)].statements[i] {
                Statement::Call(call) if call.inputs.len() == 2 => call.inputs.swap(0, 1),
                Statement::StructConstruct(pack) => pack.inputs.swap(0, 1),
                Statement::StructDestructure(unpack) => unpack.outputs.swap(0, 1),
                _ => continue,
            }
            assert!(product(db, &test).is_none());
        }
    }
}
