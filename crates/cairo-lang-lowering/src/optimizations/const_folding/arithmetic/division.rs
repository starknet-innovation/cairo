//! Reconstruct exact wide results from a one-word Euclidean division.
//! The caller is responsible for proving exclusive use of the verification
//! token and removing the verifier together with the wide division.
use cairo_lang_semantic::corelib::{CorelibSemantic, core_nonzero_ty};
use cairo_lang_semantic::helper::ModuleHelper;
use cairo_lang_semantic::items::constant::ConstValue;
use num_traits::{ToPrimitive, Zero};
use salsa::Database;

use super::super::{ConstFoldingContext, VarInfo};
use super::Target;
use crate::ids::{FunctionId, SemanticFunctionIdEx};
use crate::{Statement, StatementCall, StatementStructConstruct, VarUsage, Variable, VariableId};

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
    ) -> Option<Vec<Statement<'db>>> {
        let db = self.db;
        let core = db.core_info();
        let location = call.location;
        let ([x, y], &[q, r, _]) = (call.inputs.as_slice(), call.outputs.as_slice()) else {
            return None;
        };
        let low = self.single_word(x.var_id)?;
        let (divisor, high) = self.literal_divisor(y.var_id)?;
        if [q, r].iter().any(|&out| self.variables[out].ty != core.u256)
            || (high == 0 && divisor != 1 && !Target::get(db).u128_div_rem)
        {
            return None;
        }
        let mut code = Vec::new();
        let zero = VarUsage {
            var_id: self.variables.alloc(Variable::with_default_context(db, core.u128, location)),
            location,
        };
        code.push(self.propagate_zero_and_get_statement(zero.var_id));
        let result = if high != 0 {
            // x < 2^128 <= y. No division is required.
            [zero, low]
        } else if divisor == 1 {
            [low, zero]
        } else {
            let ty = core_nonzero_ty(db, core.u128);
            let divisor_id = self.variables.alloc(Variable::with_default_context(db, ty, location));
            let constant = self.propagate_const_and_get_statement(divisor.into(), divisor_id);
            let outputs = [q, r].map(|_| {
                let var_id =
                    self.variables.alloc(Variable::with_default_context(db, core.u128, location));
                VarUsage { var_id, location }
            });
            let mut narrow = StatementCall {
                function: single_word_division(db),
                inputs: vec![low, VarUsage { var_id: divisor_id, location }],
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
                code.push(constant);
                code.push(Statement::Call(narrow));
            }
            outputs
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
