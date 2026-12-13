//! Transport runtime unsigned witnesses across non-inlined calls. The variant
//! key depends on core types, never on particular values or caller variable IDs.
use cairo_lang_utils::Intern;
use num_traits::Zero;
use salsa::Database;

use super::ConstFoldingContext;
use crate::db::{LoweringGroup, allow_parameter_specialization};
use crate::ids::{ConcreteFunctionWithBodyId, ConcreteFunctionWithBodyLongId, SpecializedFunction};
use crate::specialization::SpecializationArg;
use crate::{LoweringStage, Statement, StatementCall, VarUsage};

pub(super) fn has_widen<'db>(db: &'db dyn Database, f: ConcreteFunctionWithBodyId<'db>) -> bool {
    matches!(f.long(db), ConcreteFunctionWithBodyLongId::Specialized(id)
        if id.long(db).args.iter().any(|a| matches!(a, SpecializationArg::Widen(_))))
}

impl<'db> ConstFoldingContext<'db, '_> {
    fn witness(&self, arg: VarUsage<'db>) -> Option<(SpecializationArg<'db>, VarUsage<'db>)> {
        let src = *self.widened_from.get(&arg.var_id)?;
        let var = &self.variables[src.var_id];
        let dst = &self.variables[arg.var_id];
        let narrow = self.type_value_ranges.get(&var.ty)?;
        let wide = self.type_value_ranges.get(&dst.ty)?;
        if !narrow.min.is_zero()
            || !wide.min.is_zero()
            || wide.max.bits() > 128
            || narrow.max >= wide.max
            || var.info.copyable.is_err()
            || dst.info.droppable.is_err()
        {
            return None;
        }
        Some((SpecializationArg::Widen(var.ty), src))
    }

    pub(super) fn specialize_parameters(
        &self,
        call: &mut StatementCall<'db>,
        base: ConcreteFunctionWithBodyId<'db>,
        recursive: bool,
    ) -> Option<Statement<'db>> {
        let db = self.db;
        if self.widened_from.is_empty()
            || !crate::optimizations::OptimizationTarget::get(db).upcast
            || !call.inputs.iter().any(|arg| self.widened_from.contains_key(&arg.var_id))
        {
            return None;
        }
        let mut args = Vec::with_capacity(call.inputs.len());
        let mut inputs = Vec::with_capacity(call.inputs.len());
        let expected = if recursive {
            let ConcreteFunctionWithBodyLongId::Specialized(id) = self.caller_function.long(db)
            else {
                return None;
            };
            let layout = &id.long(db).args;
            if layout.len() != call.inputs.len() {
                return None;
            }
            Some(layout)
        } else {
            None
        };
        for (i, &arg) in call.inputs.iter().enumerate() {
            if !matches!(expected.map(|a| &a[i]), Some(SpecializationArg::NotSpecialized))
                && let Some((mode, src)) = self.witness(arg)
            {
                args.push(mode);
                inputs.push(src);
            } else {
                args.push(SpecializationArg::NotSpecialized);
                inputs.push(arg);
            }
        }
        if args.iter().all(|a| matches!(a, SpecializationArg::NotSpecialized)) {
            return None;
        }
        let id = SpecializedFunction { base, args }.intern(db);
        let variant = ConcreteFunctionWithBodyLongId::Specialized(id).intern(db);
        // Read the switch only at an eligible entry. The profitability of
        // a recursive variant must be evaluated with its own back edges
        // intact, even while the caller is compiling the wide alternative.
        if recursive {
            // Only re-enter the exact current variant. A mismatch retains
            // the wide call and disqualifies the variant at its entry site.
            if variant != self.caller_function {
                return None;
            }
        } else if !profitable(db, variant)? || !allow_parameter_specialization(db) {
            return None;
        }
        Some(Statement::Call(StatementCall {
            function: variant.function_id(db).ok()?,
            inputs,
            outputs: std::mem::take(&mut call.outputs),
            location: call.location,
            with_coupon: false,
            is_specialization_base_call: false,
        }))
    }
}

/// Require the existing compiler size gate and reject a variant which would
/// introduce a second copy of a recursive function for its remaining wide edges.
#[salsa::tracked(returns(copy))]
fn profitable<'db>(
    db: &'db dyn Database,
    variant: ConcreteFunctionWithBodyId<'db>,
) -> Option<bool> {
    let ConcreteFunctionWithBodyLongId::Specialized(id) = variant.long(db) else { return None };
    let base = id.long(db).base;
    if !db.priv_should_specialize(variant).ok()? {
        return Some(false);
    }
    let body = db.lowered_body(variant, LoweringStage::PostBaseline).ok()?;
    for (_, block) in body.blocks.iter() {
        for stmt in &block.statements {
            if let Statement::Call(call) = stmt
                && let Some(other) = call.function.body(db).ok()?
                && other != variant
                && (other == base
                    || matches!(other.long(db), ConcreteFunctionWithBodyLongId::Specialized(s)
                        if s.long(db).base == base))
            {
                return Some(false);
            }
        }
    }
    Some(true)
}
