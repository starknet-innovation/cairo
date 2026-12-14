//! Elide wide multiplication and division when a narrower computation
//! suffices. The hint and the verifier of its linear token are a unit.
//! Neither operation can be removed independently.
use cairo_lang_semantic::corelib::CorelibSemantic;
use cairo_lang_semantic::helper::ModuleHelper;
use cairo_lang_utils::unordered_hash_map::UnorderedHashMap;
use num_traits::Zero;
use salsa::Database;

use super::division::Guards;
use super::fusion::words::limbs::Splits;
use super::{ConstFoldingContext, Operation, Target};
use crate::analysis::use_sites::UseSites;
use crate::ids::{FunctionId, SemanticFunctionIdEx};
use crate::{BlockId, Lowered, Statement, StatementCall, VariableId};

#[salsa::tracked(returns(copy))]
pub(super) fn operations<'db>(db: &'db dyn Database) -> [FunctionId<'db>; 3] {
    let integer = ModuleHelper::core(db).submodule("integer");
    ["u128_guarantee_mul", "u256_safe_divmod", "u128_mul_guarantee_verify"]
        .map(|name| integer.function_id(name, vec![]).lowered(db))
}

pub(in crate::optimizations::const_folding) struct Pairs<'db> {
    pub(in crate::optimizations::const_folding) guards: Guards<'db>,
    pub(in crate::optimizations::const_folding) splits: Splits,
    product: FunctionId<'db>,
    division: FunctionId<'db>,
    verify: FunctionId<'db>,
    consumers: UnorderedHashMap<VariableId, (BlockId, usize)>,
    removed: UnorderedHashMap<VariableId, (BlockId, usize)>,
}

impl<'db> Pairs<'db> {
    pub(in crate::optimizations::const_folding) fn analyze(
        db: &'db dyn Database,
        lowered: &Lowered<'db>,
    ) -> Option<Self> {
        let [product, division, verify] = operations(db);
        if !lowered.blocks.iter().any(|(_, b)| {
            b.statements.iter().any(|s| matches!(s, Statement::Call(c) if c.function == product || c.function == division))
        }) {
            return None;
        }
        let uses = UseSites::analyze(lowered);
        let mut guards = Guards::default();
        let mut consumers = UnorderedHashMap::default();
        for (block, b) in lowered.blocks.iter() {
            for (i, stmt) in b.statements.iter().enumerate() {
                let Statement::Call(c) = stmt else { continue };
                if c.function == division
                    && let [_, y] = c.inputs.as_slice()
                    && uses.use_count(y.var_id) == 1
                {
                    guards.single_use.insert(y.var_id, block);
                }
                if c.function != verify
                    || !c.outputs.is_empty()
                    || c.with_coupon
                    || c.is_specialization_base_call
                {
                    continue;
                }
                let [arg] = c.inputs.as_slice() else { continue };
                if uses.use_count(arg.var_id) == 1 {
                    consumers.insert(arg.var_id, (block, i));
                }
            }
        }
        Some(Self {
            product,
            division,
            verify,
            guards,
            splits: Default::default(),
            consumers,
            removed: Default::default(),
        })
    }

    pub(in crate::optimizations::const_folding) fn complete(&self) -> bool {
        self.removed.is_empty()
    }

    pub(in crate::optimizations::const_folding) fn replace(
        &mut self,
        ctx: &mut ConstFoldingContext<'db, '_>,
        block: BlockId,
        pos: usize,
        c: &StatementCall<'db>,
    ) -> Option<Vec<Statement<'db>>> {
        if c.function == self.verify {
            let [arg] = c.inputs.as_slice() else { return None };
            let site = self.removed.remove(&arg.var_id)?;
            assert_eq!(site, (block, pos));
            return Some(vec![]);
        }
        if (c.function != self.product && c.function != self.division)
            || c.with_coupon
            || c.is_specialization_base_call
        {
            return None;
        }
        let &[_, _, token] = c.outputs.as_slice() else { return None };
        let &(owner, index) = self.consumers.get(&token)?;
        if owner != block || index <= pos {
            return None;
        }
        let code = if c.function == self.division {
            ctx.narrow_division(c, &mut self.guards)?
        } else {
            let Some(code) = Self::product(ctx, c) else {
                // A full field split needs new blocks. Keep the original
                // pair intact until all local folding edits have landed.
                self.splits.consider(ctx, block, c);
                return None;
            };
            code
        };
        self.removed.insert(token, (block, index));
        Some(code)
    }

    fn product(
        ctx: &mut ConstFoldingContext<'db, '_>,
        c: &StatementCall<'db>,
    ) -> Option<Vec<Statement<'db>>> {
        let ([x, y], &[hi, lo, _]) = (c.inputs.as_slice(), c.outputs.as_slice()) else {
            return None;
        };
        if [x.var_id, y.var_id, hi, lo]
            .iter()
            .any(|v| ctx.variables[*v].ty != ctx.db.core_info().u128)
        {
            return None;
        }
        if [x, y].iter().any(|v| ctx.as_int(v.var_id).is_some_and(Zero::is_zero)) {
            return Some(vec![
                ctx.propagate_zero_and_get_statement(hi),
                ctx.propagate_zero_and_get_statement(lo),
            ]);
        }
        let target = Target::get(ctx.db);
        if !target.upcast || !target.bounded_mul {
            return None;
        }
        let mut code = Vec::new();
        ctx.emit(Operation::Mul, [*x, *y], lo, u128::MAX, c.location, &mut code)?;
        code.push(ctx.propagate_zero_and_get_statement(hi));
        Some(code)
    }
}
