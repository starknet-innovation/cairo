//! Transport runtime integer witnesses across non-inlined calls. The variant
//! key depends on core types, never on particular values or caller variable IDs.
use cairo_lang_semantic::items::constant::ConstValue;
use cairo_lang_semantic::items::structure::StructSemantic;
use cairo_lang_semantic::{ConcreteTypeId, TypeLongId};
use cairo_lang_utils::Intern;
use num_traits::{ToPrimitive, Zero};
use salsa::Database;

use super::ConstFoldingContext;
use crate::db::{LoweringGroup, allow_parameter_specialization};
use crate::ids::{ConcreteFunctionWithBodyId, ConcreteFunctionWithBodyLongId, SpecializedFunction};
use crate::inline::Mapper;
use crate::specialization::SpecializationArg;
use crate::utils::RebuilderEx;
use crate::{
    BlockEnd, BlockId, DependencyType, LoweringStage, Statement, StatementCall, VarUsage,
    VariableId,
};

// Bound work on shared DAGs, where recursively expanding the same value
// multiple times could otherwise create an exponential parameter list.
const PRODUCT_BUDGET: usize = 64;

fn carries_witness(arg: &SpecializationArg<'_>) -> bool {
    match arg {
        SpecializationArg::Widen(_) => true,
        SpecializationArg::Struct(fields) => fields.iter().any(carries_witness),
        _ => false,
    }
}

pub(super) fn has_widen<'db>(db: &'db dyn Database, f: ConcreteFunctionWithBodyId<'db>) -> bool {
    matches!(f.long(db), ConcreteFunctionWithBodyLongId::Specialized(id)
        if id.long(db).args.iter().any(carries_witness))
}

impl<'db> ConstFoldingContext<'db, '_> {
    /// Keep a genuine, strictly narrower primitive input. No signed-to-field
    /// or signed-to-unsigned conversions participate in this argument layout.
    pub(super) fn record_signed_parameter(&mut self, input: VarUsage<'db>, output: VariableId) {
        let src = self.signed_parameters.get(&input.var_id).copied().unwrap_or(input);
        let from = &self.variables[src.var_id];
        let to = &self.variables[output];
        if let Some(wide) = super::arithmetic::signed::primitive(self, to.ty)
            && wide.lo < 0
            && let Some(narrow) = super::arithmetic::signed::primitive(self, from.ty)
            && narrow.lo < 0
            && narrow != wide
            && wide.includes(narrow)
            && from.info.copyable.is_ok()
            && to.info.droppable.is_ok()
        {
            self.signed_parameters.insert(output, src);
        }
    }

    fn has_source(&self, arg: &VarUsage<'db>) -> bool {
        self.widened_from.contains_key(&arg.var_id)
            || self.signed_parameters.contains_key(&arg.var_id)
            || self.products.contains_key(&arg.var_id)
    }

    /// Only use the original SSA fields, in declaration order. Do not project
    /// from snapshots, infer a layout from a type name, or duplicate linear data.
    pub(super) fn record_product(&mut self, out: VariableId, fields: &[VarUsage<'db>]) {
        if (self.widened_from.is_empty() && self.signed_parameters.is_empty())
            || fields.len() > PRODUCT_BUDGET
            || !fields.iter().any(|a| self.has_source(a))
        {
            return;
        }
        let product = &self.variables[out];
        if product.info.copyable.is_err()
            || product.info.droppable.is_err()
            || fields.iter().any(|a| self.variables[a.var_id].info.copyable.is_err())
        {
            return;
        }
        let mut types = fields.iter().map(|a| self.variables[a.var_id].ty);
        let aligned = match product.ty.long(self.db) {
            TypeLongId::Concrete(ConcreteTypeId::Struct(id)) => self
                .db
                .concrete_struct_members(*id)
                .is_ok_and(|members| types.eq(members.values().map(|member| member.ty))),
            TypeLongId::Tuple(items) => types.eq(items.iter().copied()),
            TypeLongId::FixedSizeArray { type_id, size } => {
                size.to_int(self.db).and_then(ToPrimitive::to_usize) == Some(fields.len())
                    && types.all(|ty| ty == *type_id)
            }
            _ => false,
        };
        if aligned {
            self.products.insert(out, fields.to_vec());
        }
    }

    fn witness(&self, arg: VarUsage<'db>) -> Option<(SpecializationArg<'db>, VarUsage<'db>)> {
        if let Some(&source) = self.signed_parameters.get(&arg.var_id) {
            return Some((SpecializationArg::Widen(self.variables[source.var_id].ty), source));
        }
        let src = *self.widened_from.get(&arg.var_id)?;
        let var = &self.variables[src.var_id];
        let dst = &self.variables[arg.var_id];
        let narrow = self.type_value_ranges.get(&var.ty)?;
        if dst.ty != self.felt252 {
            let wide = self.type_value_ranges.get(&dst.ty)?;
            if !wide.min.is_zero() || wide.max.bits() > 128 || narrow.max >= wide.max {
                return None;
            }
        }
        if !narrow.min.is_zero()
            || narrow.max.bits() > 128
            || var.info.copyable.is_err()
            || dst.info.droppable.is_err()
        {
            return None;
        }
        Some((SpecializationArg::Widen(var.ty), src))
    }

    /// Refine a profitable constant layout before committing it. A zero
    /// component and a widened operand can eliminate different proofs in
    /// the same callee. Visit one level of product fields in ABI order.
    /// A constant consumes no input, an ordinary input consumes exactly
    /// one, and the narrower SSA value replaces that same input slot.
    pub(super) fn refine_product(
        &self,
        incumbent: ConcreteFunctionWithBodyId<'db>,
        inputs: &[VarUsage<'db>],
    ) -> Option<(ConcreteFunctionWithBodyId<'db>, Vec<VarUsage<'db>>)> {
        let db = self.db;
        if (self.widened_from.is_empty() && self.signed_parameters.is_empty())
            || inputs.len() > PRODUCT_BUDGET
            || !inputs.iter().any(|v| self.has_source(v))
            || !db.optimizations().parameter_ranges()
            || !crate::optimizations::OptimizationTarget::get(db).upcast
        {
            return None;
        }
        let ConcreteFunctionWithBodyLongId::Specialized(id) = incumbent.long(db) else {
            return None;
        };
        let layout = id.long(db);
        use SpecializationArg::{NotSpecialized, Struct};
        if layout.args.len() > PRODUCT_BUDGET || !layout.args.iter().any(|a| matches!(a, Struct(_)))
        {
            return None;
        }
        let mut budget = PRODUCT_BUDGET;
        let mut args = Vec::with_capacity(layout.args.len());
        let mut narrow = inputs.to_vec();
        let mut slots = narrow.iter_mut();
        let mut changed = false;
        for arg in &layout.args {
            let fields = match arg {
                NotSpecialized => {
                    slots.next()?;
                    args.push(NotSpecialized);
                    continue;
                }
                Struct(fields) => fields,
                _ => return None,
            };
            budget = budget.checked_sub(fields.len())?;
            let mut modes = Vec::with_capacity(fields.len());
            for field in fields {
                let mode = match field {
                    SpecializationArg::Const { value, boxed: false } => {
                        let ConstValue::Int(v, _) = value.long(db) else { return None };
                        if !v.is_zero() {
                            return None;
                        }
                        field.clone()
                    }
                    NotSpecialized => {
                        let slot = slots.next()?;
                        if let Some((mode, source)) = self.witness(*slot) {
                            *slot = source;
                            changed = true;
                            mode
                        } else {
                            NotSpecialized
                        }
                    }
                    _ => return None,
                };
                modes.push(mode);
            }
            args.push(Struct(modes));
        }
        let base = layout.base;
        if !changed
            || slots.next().is_some()
            || db
                .concrete_in_cycle(base, DependencyType::Call, LoweringStage::PreOptimizations)
                .ok()?
            || !allow_parameter_specialization(db)
        {
            return None;
        }
        let id =
            SpecializedFunction { base, args, collection: None, narrow_result: false }.intern(db);
        let variant = ConcreteFunctionWithBodyLongId::Specialized(id).intern(db);
        if !profitable(db, variant)?
            || db.estimate_size(variant).ok()? >= db.estimate_size(incumbent).ok()?
        {
            return None;
        }
        let body = db.lowered_body(variant, LoweringStage::PostBaseline).ok()?;
        body.parameters
            .iter()
            .map(|&p| body.variables[p].ty)
            .eq(narrow.iter().map(|src| self.variables[src.var_id].ty))
            .then_some((variant, narrow))
    }

    /// A specialization first discovered after general inlining can now
    /// be a single constructor block. Rebuild that block once in place
    /// to expose the result's component facts to downstream operations.
    pub(super) fn inline_specialized_body(
        &mut self,
        call: &StatementCall<'db>,
    ) -> Option<Vec<Statement<'db>>> {
        let &[output] = call.outputs.as_slice() else { return None };
        if (self.products.is_empty()
            && self.widened_from.is_empty()
            && self.signed_parameters.is_empty())
            || call.with_coupon
            || call.is_specialization_base_call
        {
            return None;
        }
        let db = self.db;
        let function = call.function.body(db).ok()??;
        let ConcreteFunctionWithBodyLongId::Specialized(id) = function.long(db) else {
            return None;
        };
        let variant = id.long(db);
        let product = !self.products.is_empty()
            && variant.args.iter().any(|arg| {
                matches!(arg, SpecializationArg::Struct(fields)
            if fields.iter().any(carries_witness) &&
            fields.iter().any(|a| matches!(a, SpecializationArg::Const{..})))
            });
        let arithmetic = !variant.narrow_result
            && !variant.args.is_empty()
            && variant.args.iter().all(|a| matches!(a, SpecializationArg::Widen(_)));
        if function == self.caller_function
            || (!product && !arithmetic)
            || !db.priv_should_inline(function).ok()?
        {
            return None;
        }
        let lowered = db.lowered_body(function, LoweringStage::PostBaseline).ok()?;
        if lowered.blocks.len() != 1
            || !lowered
                .parameters
                .iter()
                .map(|&p| lowered.variables[p].ty)
                .eq(call.inputs.iter().map(|v| self.variables[v.var_id].ty))
        {
            return None;
        }
        let block = &lowered.blocks[BlockId::root()];
        let BlockEnd::Return(values, _) = &block.end else { return None };
        let [value] = values.as_slice() else { return None };
        // A direct result of the final single-output statement is
        // fresh in SSA. Redirect just its definition after mapping the
        // body, leaving any return aliases to the ordinary call path.
        let last = block.statements.last()?;
        if last.outputs() != [value.var_id]
            || lowered.variables[value.var_id].ty != self.variables[output].ty
        {
            return None;
        }
        if product {
            if block.statements.len() > 16 || !matches!(last, Statement::StructConstruct(_)) {
                return None;
            }
        } else if !self.small_arithmetic(&block.statements) {
            return None;
        }
        let mut mapper = Mapper::new(db, self.variables, lowered, call.clone(), 0);
        let mut code: Vec<_> =
            block.statements.iter().map(|s| mapper.rebuild_statement(s)).collect();
        code.last_mut()?.outputs_mut()[0] = output;
        Some(code)
    }

    /// Only duplicate straight-line bounded arithmetic, lossless
    /// casts and the constructors of the return value. A source-level
    /// panic envelope may have become an unconditional success here.
    fn small_arithmetic(&self, stmts: &[Statement<'db>]) -> bool {
        if stmts.len() > 32 {
            return false;
        }
        let mut arithmetic = 0;
        let lib = self.libfunc_info;
        for stmt in stmts {
            match stmt {
                Statement::StructConstruct(_) | Statement::EnumConstruct(_) => (),
                Statement::Const(c) if !c.boxed => (),
                Statement::Call(c)
                    if !c.with_coupon && !c.is_specialization_base_call && c.outputs.len() == 1 =>
                {
                    let Some((id, _)) = c.function.get_extern(self.db) else { return false };
                    if c.inputs.len() == 1 && lib.upcast_fns.contains(&id) {
                        continue;
                    }
                    if c.inputs.len() != 2
                        || ![lib.bounded_int_add, lib.bounded_int_sub, lib.bounded_int_mul]
                            .contains(&id)
                    {
                        return false;
                    }
                    arithmetic += 1;
                }
                _ => return false,
            }
        }
        (1..=10).contains(&arithmetic)
    }

    /// Use the same depth-first order as the specialized signature and
    /// reconstruction code. Keep the whole argument if there is no useful
    /// witness. Re-entry must reproduce every slot of the existing layout.
    fn layout(
        &self,
        arg: VarUsage<'db>,
        expected: Option<&SpecializationArg<'db>>,
        inputs: &mut Vec<VarUsage<'db>>,
        budget: &mut usize,
    ) -> Option<SpecializationArg<'db>> {
        use SpecializationArg::{NotSpecialized, Struct};
        if !matches!(expected, Some(NotSpecialized)) {
            if let Some((mode, source)) = self.witness(arg) {
                inputs.push(source);
                return Some(mode);
            }
            if let Some(fields) = self.products.get(&arg.var_id) {
                *budget = budget.checked_sub(fields.len())?;
                let slots = match expected {
                    Some(Struct(slots)) if fields.len() == slots.len() => Some(slots),
                    Some(_) => return None,
                    None => None,
                };
                let start = inputs.len();
                let mut modes = Vec::with_capacity(fields.len());
                for (i, &field) in fields.iter().enumerate() {
                    modes.push(self.layout(field, slots.map(|s| &s[i]), inputs, budget)?);
                }
                if modes.iter().any(|m| !matches!(m, NotSpecialized)) {
                    return Some(Struct(modes));
                }
                inputs.truncate(start);
            }
        }
        inputs.push(arg);
        Some(NotSpecialized)
    }

    pub(super) fn specialize_parameters(
        &self,
        call: &mut StatementCall<'db>,
        base: ConcreteFunctionWithBodyId<'db>,
        recursive: bool,
    ) -> Option<Statement<'db>> {
        let db = self.db;
        if (self.widened_from.is_empty() && self.signed_parameters.is_empty())
            || !crate::optimizations::OptimizationTarget::get(db).upcast
            || !call.inputs.iter().any(|arg| self.has_source(arg))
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
        let mut budget = PRODUCT_BUDGET;
        for (i, &arg) in call.inputs.iter().enumerate() {
            args.push(self.layout(arg, expected.map(|a| &a[i]), &mut inputs, &mut budget)?);
        }
        if args.iter().all(|a| matches!(a, SpecializationArg::NotSpecialized)) {
            return None;
        }
        let id =
            SpecializedFunction { base, args, collection: None, narrow_result: false }.intern(db);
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
