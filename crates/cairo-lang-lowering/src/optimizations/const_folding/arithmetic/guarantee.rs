//! Lower a proven single-word u128 product using the exact Sierra result
//! interval. The wide hint and the verifier of its linear token are a unit.
//! Neither operation can be removed independently.
use cairo_lang_semantic::corelib::CorelibSemantic;
use cairo_lang_semantic::helper::ModuleHelper;
use cairo_lang_utils::unordered_hash_map::UnorderedHashMap;
use salsa::Database;

use super::{ConstFoldingContext, Operation, Target};
use crate::analysis::use_sites::UseSites;
use crate::ids::{FunctionId, SemanticFunctionIdEx};
use crate::{BlockId, Lowered, Statement, StatementCall, VariableId};

#[salsa::tracked(returns(copy))]
fn operations<'db>(db: &'db dyn Database) -> [FunctionId<'db>; 2] {
    let integer = ModuleHelper::core(db).submodule("integer");
    ["u128_guarantee_mul", "u128_mul_guarantee_verify"]
        .map(|name| integer.function_id(name, vec![]).lowered(db))
}

pub(in crate::optimizations::const_folding) struct Pairs<'db> {
    product: FunctionId<'db>,
    verify: FunctionId<'db>,
    consumers: UnorderedHashMap<VariableId, (BlockId, usize)>,
    removed: UnorderedHashMap<VariableId, (BlockId, usize)>,
}

impl<'db> Pairs<'db> {
    pub(in crate::optimizations::const_folding) fn analyze(
        db: &'db dyn Database,
        lowered: &Lowered<'db>,
    ) -> Option<Self> {
        let [product, verify] = operations(db);
        if !lowered.blocks.iter().any(|(_, b)| {
            b.statements.iter().any(|s| matches!(s, Statement::Call(c) if c.function == product))
        }) {
            return None;
        }
        let target = Target::get(db);
        if !target.upcast || !target.bounded_mul {
            return None;
        }
        let uses = UseSites::analyze(lowered);
        let mut consumers = UnorderedHashMap::default();
        for (block, b) in lowered.blocks.iter() {
            for (i, stmt) in b.statements.iter().enumerate() {
                let Statement::Call(c) = stmt else { continue };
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
        Some(Self { product, verify, consumers, removed: Default::default() })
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
        if c.function != self.product || c.with_coupon || c.is_specialization_base_call {
            return None;
        }
        let ([x, y], &[hi, lo, token]) = (c.inputs.as_slice(), c.outputs.as_slice()) else {
            return None;
        };
        let &(owner, index) = self.consumers.get(&token)?;
        if owner != block
            || index <= pos
            || [x.var_id, y.var_id, hi, lo]
                .iter()
                .any(|v| ctx.variables[*v].ty != ctx.db.core_info().u128)
        {
            return None;
        }
        let mut code = Vec::new();
        ctx.emit(Operation::Mul, [*x, *y], lo, u128::MAX, c.location, &mut code)?;
        code.push(ctx.propagate_zero_and_get_statement(hi));
        self.removed.insert(token, (block, index));
        Some(code)
    }
}
