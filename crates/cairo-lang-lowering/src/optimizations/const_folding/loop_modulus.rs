//! Recover a singleton divisor on every iteration of a generated loop.
//! A literal empty output array and an initial index are transient facts.
//! Specializing them together with a modulus can obscure the invariant.
use cairo_lang_semantic::helper::ModuleHelper;
use cairo_lang_semantic::items::constant::ConstValue;
use cairo_lang_utils::Intern;
use salsa::Database;

use super::ConstFoldingContext;
use crate::db::{LoweringGroup, allow_parameter_specialization};
use crate::ids::{ConcreteFunctionWithBodyId, ConcreteFunctionWithBodyLongId, SpecializedFunction};
use crate::specialization::SpecializationArg;
use crate::{LoweringStage, Statement, StatementCall};

impl<'db> ConstFoldingContext<'db, '_> {
    pub(super) fn specialize_loop_modulus(
        &self,
        call: &mut StatementCall<'db>,
        base: ConcreteFunctionWithBodyId<'db>,
    ) -> Option<Statement<'db>> {
        let db = self.db;
        let target = crate::optimizations::OptimizationTarget::get(db);
        if !target.upcast || !target.bounded_div_rem || !allow_parameter_specialization(db) {
            return None;
        }
        for (slot, input) in call.inputs.iter().enumerate() {
            let Some(value) = self.as_const(input.var_id) else { continue };
            let ConstValue::NonZero(inner) = value.long(db) else { continue };
            let ConstValue::Int(divisor, _) = inner.long(db) else { continue };
            if divisor <= &1.into() || divisor.bits() > 122 || !invariant(db, base, slot)? {
                continue;
            }
            let mut args = vec![SpecializationArg::NotSpecialized; call.inputs.len()];
            args[slot] = SpecializationArg::Const { value, boxed: false };
            let id = SpecializedFunction { base, args, collection: None, narrow_result: false }
                .intern(db);
            let variant = ConcreteFunctionWithBodyLongId::Specialized(id).intern(db);
            if !closed(db, variant)? {
                continue;
            }
            let mut inputs = call.inputs.clone();
            inputs.remove(slot);
            return Some(Statement::Call(StatementCall {
                function: variant.function_id(db).ok()?,
                inputs,
                outputs: std::mem::take(&mut call.outputs),
                location: call.location,
                with_coupon: false,
                is_specialization_base_call: false,
            }));
        }
        None
    }
}

/// Every backedge must pass the original SSA value at the same position.
/// Do not specialize when any edge changes the divisor.
#[salsa::tracked(returns(copy))]
fn invariant<'db>(
    db: &'db dyn Database,
    base: ConcreteFunctionWithBodyId<'db>,
    slot: usize,
) -> Option<bool> {
    let body = db.lowered_body(base, LoweringStage::PostBaseline).ok()?;
    let param = *body.parameters.get(slot)?;
    let op = ModuleHelper::core(db).submodule("integer").extern_function_id("u128_safe_divmod");
    let (mut used, mut edge) = (false, false);
    for (_, block) in body.blocks.iter() {
        for stmt in &block.statements {
            let Statement::Call(call) = stmt else { continue };
            if call.function.body(db).ok()? == Some(base) {
                if call.inputs.get(slot)?.var_id != param {
                    return Some(false);
                }
                edge = true;
            } else if call.function.get_extern(db).is_some_and(|(id, _)| id == op)
                && call.inputs.get(1)?.var_id == param
            {
                used = true;
            }
        }
    }
    Some(used && edge)
}

/// The specialized body must actually contain a bounded reduction, and
/// must close over itself. Reject variants that retain a wide recursive copy.
#[salsa::tracked(returns(copy))]
fn closed<'db>(db: &'db dyn Database, variant: ConcreteFunctionWithBodyId<'db>) -> Option<bool> {
    let ConcreteFunctionWithBodyLongId::Specialized(id) = variant.long(db) else { return None };
    let base = id.long(db).base;
    let body = db.lowered_body(variant, LoweringStage::PostBaseline).ok()?;
    let op = ModuleHelper::core(db)
        .submodule("internal")
        .submodule("bounded_int")
        .extern_function_id("bounded_int_div_rem");
    let (mut used, mut edge) = (false, false);
    for (_, block) in body.blocks.iter() {
        for stmt in &block.statements {
            let Statement::Call(call) = stmt else { continue };
            if let Some(target) = call.function.body(db).ok()? {
                if target == variant {
                    edge = true;
                } else if target == base
                    || matches!(target.long(db),
                    ConcreteFunctionWithBodyLongId::Specialized(other) if other.long(db).base == base)
                {
                    return Some(false);
                }
            } else if call.function.get_extern(db).is_some_and(|(id, _)| id == op) {
                used = true;
            }
        }
    }
    Some(used && edge)
}
