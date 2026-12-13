//! Reconstruct exact wide results from a one-word Euclidean division.
//! The caller is responsible for proving exclusive use of the verification
//! token and removing the verifier together with the wide division.
use cairo_lang_semantic::MatchArmSelector;
use cairo_lang_semantic::corelib::{
    CorelibSemantic, core_nonzero_ty, jump_nz_nonzero_variant, jump_nz_zero_variant,
};
use cairo_lang_semantic::helper::ModuleHelper;
use cairo_lang_semantic::items::constant::ConstValue;
use cairo_lang_utils::unordered_hash_map::UnorderedHashMap;
use num_traits::{ToPrimitive, Zero};
use salsa::Database;

use super::super::{ConstFoldingContext, VarInfo};
use super::Target;
use crate::blocks::Blocks;
use crate::ids::{FunctionId, SemanticFunctionIdEx};
use crate::{
    BlockEnd, BlockId, MatchInfo, Statement, StatementCall, StatementStructConstruct, VarUsage,
    Variable, VariableId,
};

/// A runtime guard may change representation only when its payload has a
/// single use by the division in its nonzero arm. Defer editing the guard
/// until both the division and the matching verifier have been replaced.
#[derive(Default)]
pub(in crate::optimizations::const_folding) struct Guards<'db> {
    pub(super) single_use: UnorderedHashMap<VariableId, BlockId>,
    candidates: UnorderedHashMap<VariableId, (BlockId, VarUsage<'db>)>,
    edits: Vec<(BlockId, VarUsage<'db>, VariableId, FunctionId<'db>)>,
}

impl<'db> Guards<'db> {
    pub(in crate::optimizations::const_folding) fn observe(
        &mut self,
        ctx: &ConstFoldingContext<'db, '_>,
        block: BlockId,
        end: &BlockEnd<'db>,
    ) {
        if self.single_use.is_empty() {
            return;
        }
        let BlockEnd::Match { info: MatchInfo::Extern(info) } = end else { return };
        let ([input], [zero, nz]) = (info.inputs.as_slice(), info.arms.as_slice()) else { return };
        let &[payload] = nz.var_ids.as_slice() else { return };
        let db = ctx.db;
        let ty = db.core_info().u256;
        if self.single_use.get(&payload) == Some(&nz.block_id)
            && zero.block_id != nz.block_id
            && zero.var_ids.is_empty()
            && info.function == ctx.type_info[&ty].is_zero
            && ctx.variables[payload].ty == core_nonzero_ty(db, ty)
            && zero.arm_selector == MatchArmSelector::VariantId(jump_nz_zero_variant(db, ty))
            && nz.arm_selector == MatchArmSelector::VariantId(jump_nz_nonzero_variant(db, ty))
            && let Some(low) = ctx.single_word(input.var_id)
        {
            self.candidates.insert(payload, (block, low));
        }
    }

    fn narrow(
        &mut self,
        ctx: &mut ConstFoldingContext<'db, '_>,
        y: VarUsage<'db>,
    ) -> Option<VarUsage<'db>> {
        let db = ctx.db;
        let target = Target::get(db);
        if !target.u128_is_zero || !target.u128_div_rem {
            return None;
        }
        let (block, low) = self.candidates.remove(&y.var_id)?;
        let ty = db.core_info().u128;
        let var_id = ctx.variables.alloc(Variable::with_default_context(
            db,
            core_nonzero_ty(db, ty),
            y.location,
        ));
        self.edits.push((block, low, var_id, ctx.type_info[&ty].is_zero));
        Some(VarUsage { var_id, location: y.location })
    }

    pub(in crate::optimizations::const_folding) fn apply(
        self,
        db: &'db dyn Database,
        blocks: &mut Blocks<'db>,
    ) {
        for (block, low, payload, function) in self.edits {
            let BlockEnd::Match { info: MatchInfo::Extern(info) } = &mut blocks[block].end else {
                unreachable!()
            };
            let ty = db.core_info().u128;
            info.function = function;
            info.inputs[0] = low;
            info.arms[0].arm_selector = MatchArmSelector::VariantId(jump_nz_zero_variant(db, ty));
            info.arms[1].arm_selector =
                MatchArmSelector::VariantId(jump_nz_nonzero_variant(db, ty));
            info.arms[1].var_ids[0] = payload;
        }
    }
}

#[salsa::tracked(returns(copy))]
fn single_word_division<'db>(db: &'db dyn Database) -> FunctionId<'db> {
    ModuleHelper::core(db).submodule("integer").function_id("u128_safe_divmod", vec![]).lowered(db)
}

impl<'db> ConstFoldingContext<'db, '_> {
    /// A real u128 definition and a statically known zero, in declaration order.
    fn single_word(&self, wide: VariableId) -> Option<VarUsage<'db>> {
        let core = self.db.core_info();
        if self.variables[wide].ty != core.u256 {
            return None;
        }
        let VarInfo::Struct(fields) = self.var_info.get(&wide)?.as_ref() else { return None };
        let [Some(low), Some(high)] = fields.as_slice() else { return None };
        let VarInfo::Var(low) = low.as_ref() else { return None };
        let VarInfo::Const(high) = high.as_ref() else { return None };
        let ConstValue::Int(value, ty) = high.long(self.db) else { return None };
        (self.variables[low.var_id].ty == core.u128 && *ty == core.u128 && value.is_zero())
            .then_some(*low)
    }

    /// A valid, canonical NonZero<u256> literal encoded as (low, high).
    fn literal_divisor(&self, rhs: VariableId) -> Option<(u128, u128)> {
        let db = self.db;
        let core = db.core_info();
        if self.variables[rhs].ty != core_nonzero_ty(db, core.u256) {
            return None;
        }
        let ConstValue::NonZero(inner) = self.as_const(rhs)?.long(db) else { return None };
        let ConstValue::Struct(fields, ty) = inner.long(db) else { return None };
        let [low, high] = fields.as_slice() else { return None };
        let ConstValue::Int(low, lt) = low.long(db) else { return None };
        let ConstValue::Int(high, ht) = high.long(db) else { return None };
        let limbs = (low.to_u128()?, high.to_u128()?);
        (*ty == core.u256 && *lt == core.u128 && *ht == core.u128 && limbs != (0, 0))
            .then_some(limbs)
    }

    pub(super) fn narrow_division(
        &mut self,
        call: &StatementCall<'db>,
        guards: &mut Guards<'db>,
    ) -> Option<Vec<Statement<'db>>> {
        let db = self.db;
        let core = db.core_info();
        let location = call.location;
        let ([x, y], &[q, r, _]) = (call.inputs.as_slice(), call.outputs.as_slice()) else {
            return None;
        };
        let low = self.single_word(x.var_id)?;
        let literal = self.literal_divisor(y.var_id);
        if [q, r].iter().any(|&out| self.variables[out].ty != core.u256)
            || (matches!(literal, Some((d, 0)) if d != 1) && !Target::get(db).u128_div_rem)
        {
            return None;
        }
        let mut code = Vec::new();
        let mut constant = None;
        let divisor = match literal {
            Some((1, 0)) => None,
            Some((d, 0)) => {
                let ty = core_nonzero_ty(db, core.u128);
                let var_id = self.variables.alloc(Variable::with_default_context(db, ty, location));
                constant = Some(self.propagate_const_and_get_statement(d.into(), var_id));
                Some(VarUsage { var_id, location })
            }
            Some(_) => None,
            None => Some(guards.narrow(self, *y)?),
        };
        let zero = VarUsage {
            var_id: self.variables.alloc(Variable::with_default_context(db, core.u128, location)),
            location,
        };
        code.push(self.propagate_zero_and_get_statement(zero.var_id));
        let result = if let Some(divisor) = divisor {
            let outputs = [q, r].map(|_| {
                let var_id =
                    self.variables.alloc(Variable::with_default_context(db, core.u128, location));
                VarUsage { var_id, location }
            });
            let mut narrow = StatementCall {
                function: single_word_division(db),
                inputs: vec![low, divisor],
                outputs: outputs.map(|v| v.var_id).to_vec(),
                location,
                with_coupon: false,
                is_specialization_base_call: false,
            };
            // Reuse the existing bounded divisor rule when its cost and field
            // guards pass. The ordinary u128 op covers every other divisor.
            if let Some(casts) = self.specialize_divisor(&mut narrow) {
                code.push(Statement::Call(narrow));
                code.extend(casts);
            } else {
                code.extend(constant);
                code.push(Statement::Call(narrow));
            }
            outputs
        } else if literal == Some((1, 0)) {
            [low, zero]
        } else {
            // x < 2^128 <= y. No division is required.
            [zero, low]
        };
        for (output, value) in [q, r].into_iter().zip(result) {
            let mut stmt = Statement::StructConstruct(StatementStructConstruct {
                output,
                inputs: vec![value, zero],
            });
            self.visit_statement(&mut stmt);
            code.push(stmt);
        }
        Some(code)
    }
}
