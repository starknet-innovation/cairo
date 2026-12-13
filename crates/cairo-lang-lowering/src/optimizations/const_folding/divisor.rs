//! Preserve the exact result bounds of unsigned division by a constant.
//! The Sierra signature derives both intervals from the actual operand types.
use cairo_lang_defs::ids::ModuleItemId;
use cairo_lang_filesystem::ids::SmolStrId;
use cairo_lang_semantic::GenericArgumentId;
use cairo_lang_semantic::corelib::{
    CorelibSemantic, bounded_int_ty, core_nonzero_ty, try_extract_bounded_int_type,
};
use cairo_lang_semantic::helper::ModuleHelper;
use cairo_lang_semantic::items::constant::ConstValue;
use cairo_lang_semantic::items::imp::{ConcreteImplLongId, ImplLongId};
use cairo_lang_semantic::items::module::ModuleSemantic;
use cairo_lang_utils::Intern;
use num_traits::Zero;

use super::ConstFoldingContext;
use crate::ids::SemanticFunctionIdEx;
use crate::{Statement, StatementCall, StatementConst, VarUsage, Variable};

impl<'db> ConstFoldingContext<'db, '_> {
    pub(super) fn specialize_divisor(
        &mut self,
        call: &mut StatementCall<'db>,
    ) -> Option<[Statement<'db>; 2]> {
        let db = self.db;
        if call.with_coupon || call.is_specialization_base_call || call.inputs.len() != 2 {
            return None;
        }
        let (id, args) = call.function.get_extern(db)?;
        // The only nongeneric entries are the core unsigned safe_divmod functions.
        if !args.is_empty() || !self.div_rem_fns.contains(&id) {
            return None;
        }
        let target = crate::optimizations::OptimizationTarget::get(db);
        if !target.upcast || !target.bounded_div_rem {
            return None;
        }
        let ty = self.variables[call.inputs[0].var_id].ty;
        let range = self.type_value_ranges.get(&ty)?;
        let divisor = self.as_int(call.inputs[1].var_id)?;
        // Ensure (d + 1) * 2^128 < p, the KnownSmallRhs algorithm.
        if !range.min.is_zero()
            || range.max.bits() > 128
            || divisor <= &1.into()
            || divisor.bits() > 122
            || divisor > &range.max
            || call.outputs.iter().any(|&out| self.variables[out].ty != ty)
        {
            return None;
        }
        // A preceding split may already provide a smaller type for the dividend.
        // Pass that SSA value itself to Sierra. A bound in the analysis alone
        // cannot change the signature of the emitted operation.
        let (input, lhs, upper) = self
            .widened_from
            .get(&call.inputs[0].var_id)
            .and_then(|&source| {
                let inner = self.variables[source.var_id].ty;
                let (lo, hi) = try_extract_bounded_int_type(db, inner)?;
                let max = hi.to_int(db)?;
                (lo.to_int(db)?.is_zero() && max >= divisor && max < &range.max)
                    .then_some((source, inner, max))
            })
            .unwrap_or((call.inputs[0], ty, &range.max));
        let rhs = bounded_int_ty(db, divisor.clone(), divisor.clone());
        let quotient = bounded_int_ty(db, 0.into(), upper / divisor);
        let remainder = bounded_int_ty(db, 0.into(), divisor - 1);
        let value = ConstValue::Int(divisor.clone(), rhs).intern(db);
        let nz = ConstValue::NonZero(value).intern(db);

        // Use the existing DivRemHelper witness. The types here must agree with
        // BoundedIntDivRemLibfunc::specialize_signature, independently checked by Sierra.
        let core = ModuleHelper::core(db);
        let helpers = core.submodule("integer").submodule("signed_div_rem").submodule("impls");
        let ModuleItemId::Impl(impl_def_id) =
            db.module_item_by_name(helpers.id, SmolStrId::from(db, "DivRem")).ok()??
        else {
            return None;
        };
        let generic_args = [lhs, rhs, quotient, remainder].map(GenericArgumentId::Type).to_vec();
        let witness = ConcreteImplLongId { impl_def_id, generic_args }.intern(db);
        let args = vec![
            GenericArgumentId::Type(lhs),
            GenericArgumentId::Type(rhs),
            GenericArgumentId::Impl(ImplLongId::Concrete(witness).intern(db)),
        ];
        let function = core
            .submodule("internal")
            .submodule("bounded_int")
            .function_id("bounded_int_div_rem", args)
            .lowered(db);
        let location = call.location;
        let constant = self.variables.alloc(Variable::with_default_context(
            db,
            core_nonzero_ty(db, rhs),
            location,
        ));
        self.additional_stmts.push(Statement::Const(StatementConst::new_flat(nz, constant)));
        call.inputs[0] = input;
        call.inputs[1].var_id = constant;
        call.function = function;
        Some([(0, quotient), (1, remainder)].map(|(index, from)| {
            let wide = call.outputs[index];
            let narrow = self.variables.alloc(Variable::with_default_context(db, from, location));
            call.outputs[index] = narrow;
            let src = VarUsage { var_id: narrow, location };
            self.widened_from.insert(wide, src);
            let args = [from, ty].map(GenericArgumentId::Type).to_vec();
            Statement::Call(StatementCall {
                function: db.core_info().upcast_fn.concretize(db, args).lowered(db),
                inputs: vec![src],
                outputs: vec![wide],
                location,
                with_coupon: false,
                is_specialization_base_call: false,
            })
        }))
    }
}
