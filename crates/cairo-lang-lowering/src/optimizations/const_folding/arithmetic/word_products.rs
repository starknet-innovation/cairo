//! Represent checked u256 expression trees by exact field elements.
//!
//! Plan on the organized CFG, before inlining turns each product into
//! three independent wide multiplies. Keep every operation at its own
//! definition. This avoids hoisting partial arithmetic or crossing
//! effects, even when a consumer is in another block.
use cairo_lang_filesystem::ids::SmolStrId;
use cairo_lang_semantic::corelib::{CorelibSemantic, get_core_enum_concrete_variant, get_panic_ty};
use cairo_lang_semantic::helper::ModuleHelper;
use cairo_lang_semantic::items::constant::{ConstValue, ConstValueId};
use cairo_lang_semantic::{GenericArgumentId, MatchArmSelector, TypeLongId};
use cairo_lang_utils::Intern;
use cairo_lang_utils::unordered_hash_map::UnorderedHashMap;
use num_bigint::BigInt;
use num_traits::ToPrimitive;
use salsa::Database;

use super::super::priv_const_folding_info;
use super::{Emitter, Operation, call_at, narrow, operator, word_layout};
use crate::analysis::DefLocation;
use crate::analysis::def_site::{DefSiteAnalysis, DefSites};
use crate::analysis::forward::compute_predecessor_counts;
use crate::analysis::use_sites::UseSites;
use crate::ids::{LocationId, SemanticFunctionIdEx};
use crate::optimizations::validate::validate;
use crate::reorganize_blocks::reorganize_blocks;
use crate::{
    BlockEnd, BlockId, Lowered, MatchInfo, Statement, StatementCall, StatementStructConstruct,
    VarUsage, VariableId,
};

enum Input<'db> {
    Widen(VarUsage<'db>),
    Literal(BigInt),
    Earlier(usize),
}

struct Node<'db> {
    block: BlockId,
    location: LocationId<'db>,
    operation: Operation,
    inputs: [Input<'db>; 2],
    limit: BigInt,
    next: BlockId,
    output: VariableId,
    selected: bool,
    export: bool,
}

/// Every leaf is nonnegative. Recompute the exact natural upper
/// endpoint at each operation, including interior nodes. A range below
/// 2^251 fits both the field and the original checked u256 operator.
fn endpoint(operation: Operation, left: &BigInt, right: &BigInt) -> Option<BigInt> {
    let bound = match operation {
        Operation::Add => left + right,
        Operation::Mul => left * right,
        Operation::Sub => return None,
    };
    (bound.bits() <= 251).then_some(bound)
}

struct Plan<'db, 'a> {
    db: &'db dyn Database,
    lowered: &'a Lowered<'db>,
    defs: DefSites,
    uses: UseSites,
    preds: Vec<usize>,
    indices: UnorderedHashMap<VariableId, usize>,
    nodes: Vec<Node<'db>>,
}

impl<'db> Plan<'db, '_> {
    fn input(&self, value: VariableId, slots: usize) -> Option<(Input<'db>, BigInt)> {
        let db = self.db;
        if self.lowered.variables[value].ty != db.core_info().u256 {
            return None;
        }
        if let Some(&i) = self.indices.get(&value) {
            // One owner per private result, counting both slots of x+x.
            // A second owner instead receives an ordinary two-limb word.
            return (self.uses.use_count(value) == slots)
                .then(|| (Input::Earlier(i), self.nodes[i].limit.clone()));
        }
        let definition = |v: VariableId| match self.defs[v.index()] {
            Some(DefLocation::Statement((b, i))) => Some(&self.lowered.blocks[b].statements[i]),
            _ => None,
        };
        match definition(value)? {
            Statement::Call(call) => {
                let arg = narrow::conversion(db, self.lowered, call)?;
                if matches!(definition(arg.var_id), Some(Statement::Const(_))) {
                    return None;
                }
                let ty = self.lowered.variables[arg.var_id].ty;
                let limit = priv_const_folding_info(db).unsigned_interval(db, ty)?.hi;
                Some((Input::Widen(arg), limit.into()))
            }
            Statement::Const(c) if !c.boxed => {
                let ConstValue::Struct(parts, ty) = c.value.long(db) else { return None };
                let [lo, hi] = parts.as_slice() else { return None };
                if *ty != db.core_info().u256 {
                    return None;
                }
                let limb = |v: &ConstValueId<'db>| v.to_int(db)?.to_u128().map(BigInt::from);
                let n: BigInt = limb(lo)? + (limb(hi)? << 128);
                (n > 1.into() && n.bits() <= 251).then(|| (Input::Literal(n.clone()), n))
            }
            _ => None,
        }
    }

    /// Only the standard core arithmetic implementations may discharge a
    /// panic path. Require the original successful tuple and projection.
    fn project(&self, b: BlockId, call: &StatementCall<'db>) -> Option<(BlockId, VariableId)> {
        let db = self.db;
        let word = db.core_info().u256;
        let tuple_ty = TypeLongId::Tuple(vec![word]).intern(db);
        let BlockEnd::Match { info: MatchInfo::Enum(end) } = &self.lowered.blocks[b].end else {
            return None;
        };
        let [ok, err] = end.arms.as_slice() else { return None };
        let [tuple] = ok.var_ids.as_slice() else { return None };
        let next = ok.block_id;
        let variant = |name| {
            MatchArmSelector::VariantId(get_core_enum_concrete_variant(
                db,
                SmolStrId::from(db, "PanicResult"),
                vec![GenericArgumentId::Type(tuple_ty)],
                SmolStrId::from(db, name),
            ))
        };
        let result = call.outputs[0];
        if end.input.var_id != result
            || self.uses.use_count(result) != 1
            || self.lowered.variables[result].ty != get_panic_ty(db, tuple_ty)
            || ok.arm_selector != variant("Ok")
            || err.arm_selector != variant("Err")
            || next.0 <= b.0
            || self.preds[next.0] != 1
            || self.uses.use_count(*tuple) != 1
            || self.lowered.variables[*tuple].ty != tuple_ty
        {
            return None;
        }
        let Statement::StructDestructure(projection) =
            self.lowered.blocks[next].statements.first()?
        else {
            return None;
        };
        let [out] = projection.outputs.as_slice() else { return None };
        (projection.input.var_id == *tuple && self.lowered.variables[*out].ty == word)
            .then_some((next, *out))
    }

    fn node(&self, block: BlockId) -> Option<Node<'db>> {
        let call = call_at(self.lowered, block)?;
        let operation = operator(self.db, call.function)?;
        if operation == Operation::Sub {
            return None;
        }
        let [a, b] = [call.inputs[0].var_id, call.inputs[1].var_id];
        let slots = if a == b { 2 } else { 1 };
        let (left, x) = self.input(a, slots)?;
        let (right, y) = self.input(b, slots)?;
        if matches!((&left, &right), (Input::Literal(_), Input::Literal(_))) {
            return None;
        }
        let limit = endpoint(operation, &x, &y)?;
        let inputs = [left, right];
        let selected = (operation == Operation::Mul && limit.bits() > 128)
            || inputs.iter().any(|i| matches!(i, Input::Earlier(k) if self.nodes[*k].selected));
        let (next, output) = self.project(block, call)?;
        Some(Node {
            block,
            location: call.location,
            operation,
            inputs,
            limit,
            next,
            output,
            selected,
            export: true,
        })
    }

    /// Each selected root contains a wide product. Include all private
    /// dependencies, even a narrow addition preceding a multiplication.
    fn choose(mut self) -> Vec<Node<'db>> {
        for (b, _) in self.lowered.blocks.iter() {
            if let Some(node) = self.node(b) {
                self.indices.insert(node.output, self.nodes.len());
                self.nodes.push(node);
            }
        }
        for i in (0..self.nodes.len()).rev() {
            let (prev, rest) = self.nodes.split_at_mut(i);
            if rest[0].selected {
                for input in &rest[0].inputs {
                    if let Input::Earlier(k) = input {
                        prev[*k].selected = true;
                        prev[*k].export = false;
                    }
                }
            }
        }
        self.nodes
    }
}

impl<'db> Emitter<'db, '_> {
    fn polynomial(&mut self, nodes: Vec<Node<'db>>) {
        let mul = ModuleHelper::core(self.db).function_id("felt252_mul", vec![]).lowered(self.db);
        let mut values = vec![None; nodes.len()];
        for (index, node) in nodes.into_iter().enumerate() {
            if !node.selected {
                continue;
            }
            let b = node.block;
            self.location = node.location;
            self.lowered.blocks[b].statements.pop();
            let args = node.inputs.map(|input| match input {
                Input::Earlier(i) => values[i].unwrap(),
                Input::Literal(n) => self.offset(b, n),
                Input::Widen(arg) => {
                    let limb = self.as_limb(b, arg);
                    self.field(b, self.lift, vec![limb])
                }
            });
            let function = match node.operation {
                Operation::Add => self.add,
                Operation::Mul => mul,
                Operation::Sub => unreachable!(),
            };
            let value = self.field(b, function, args.to_vec());
            values[index] = Some(value);
            // The success projection is the only use of this tuple.
            self.lowered.blocks[node.next].statements.remove(0);
            let exit = if node.export {
                let (join, lo, hi) = self.split_low(b, value);
                self.lowered.blocks[join].statements.push(Statement::StructConstruct(
                    StatementStructConstruct { inputs: vec![lo, hi], output: node.output },
                ));
                join
            } else {
                b
            };
            self.jump(exit, node.next, []);
        }
    }
}

pub(super) fn fold<'db>(db: &'db dyn Database, lowered: &mut Lowered<'db>) {
    let word = db.core_info().u256;
    if !lowered.blocks.iter().any(|(b, _)| {
        call_at(lowered, b).is_some_and(|c| {
            lowered.variables[c.inputs[0].var_id].ty == word
                && operator(db, c.function) == Some(Operation::Mul)
        })
    }) || word_layout(db).is_none()
    {
        return;
    }
    let nodes = Plan {
        db,
        lowered,
        defs: DefSiteAnalysis::analyze(lowered),
        uses: UseSites::analyze(lowered),
        preds: compute_predecessor_counts(lowered),
        indices: Default::default(),
        nodes: Vec::new(),
    }
    .choose();
    let Some(first) = nodes.iter().find(|node| node.selected) else { return };
    let mut proposed = lowered.clone();
    let core = ModuleHelper::core(db);
    Emitter {
        db,
        lowered: &mut proposed,
        location: first.location,
        lift: core.submodule("integer").function_id("u128_to_felt252", vec![]).lowered(db),
        add: core.function_id("felt252_add", vec![]).lowered(db),
    }
    .polynomial(nodes);
    reorganize_blocks(&mut proposed);
    if validate(&proposed).is_ok() {
        *lowered = proposed;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn boundaries_are_checked_before_reduction() {
        let limb = BigInt::from(u128::MAX);
        let half = BigInt::from(u64::MAX);
        let price = endpoint(Operation::Mul, &limb, &half).unwrap();
        assert_eq!(price.bits(), 192);
        assert_eq!(endpoint(Operation::Add, &price, &price).unwrap().bits(), 193);
        assert_eq!(endpoint(Operation::Mul, &limb, &limb), None);
        let limit: BigInt = BigInt::from(1) << 251;
        let largest = &limit - BigInt::from(1);
        assert_eq!(endpoint(Operation::Mul, &largest, &1.into()), Some(largest.clone()));
        assert_eq!(endpoint(Operation::Add, &largest, &1.into()), None);
        assert_eq!(endpoint(Operation::Mul, &(&limit >> 1), &2.into()), None);
        assert_eq!(endpoint(Operation::Sub, &limb, &half), None);
    }
}
