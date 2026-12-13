//! Recover actual typed operands for checked arithmetic. An analysis fact alone
//! does not authorize a narrower Sierra signature.
use cairo_lang_filesystem::ids::SmolStrId;
use cairo_lang_semantic::corelib::{CorelibSemantic, bounded_int_ty, try_extract_bounded_int_type};
use cairo_lang_semantic::helper::ModuleHelper;
use cairo_lang_semantic::items::constant::ConstValue;
use cairo_lang_semantic::items::imp::{GeneratedImplItems, GeneratedImplLongId, ImplLongId};
use cairo_lang_semantic::items::trt::{ConcreteTraitLongId, TraitSemantic};
use cairo_lang_semantic::{GenericArgumentId, TypeId};
use cairo_lang_utils::Intern;
use num_traits::{ToPrimitive, Zero};

use super::ConstFoldingContext;
use crate::ids::SemanticFunctionIdEx;
use crate::optimizations::proof::{Interval, Operation, Target, select};
use crate::{
    BlockEnd, MatchExternInfo, Statement, StatementCall, StatementConst, VarUsage, Variable,
};

struct Operand<'db> {
    source: Option<VarUsage<'db>>,
    ty: TypeId<'db>,
    bounds: Interval,
}

impl<'db> ConstFoldingContext<'db, '_> {
    fn operand(&self, input: VarUsage<'db>) -> Option<Operand<'db>> {
        let db = self.db;
        if let Some(n) = self.as_int(input.var_id) {
            let value = n.to_u128()?;
            return Some(Operand {
                source: None,
                ty: bounded_int_ty(db, n.clone(), n.clone()),
                bounds: Interval { lo: value, hi: value },
            });
        }
        let source = self.widened_from.get(&input.var_id).copied().unwrap_or(input);
        let ty = self.variables[source.var_id].ty;
        let bounds = self.unsigned_interval(ty)?;
        Some(Operand { source: Some(source), ty, bounds })
    }

    pub(super) fn unsigned_interval(&self, ty: TypeId<'db>) -> Option<Interval> {
        let db = self.db;
        let bounds = if let Some(range) = self.type_value_ranges.get(&ty) {
            Interval { lo: range.min.to_u128()?, hi: range.max.to_u128()? }
        } else {
            let (lo, hi) = try_extract_bounded_int_type(db, ty)?;
            let (lo, hi) = (lo.to_int(db)?, hi.to_int(db)?);
            // The extractor matches a short type name. Require the canonical
            // core type before treating its generic arguments as a proof.
            if ty != bounded_int_ty(db, lo.clone(), hi.clone()) {
                return None;
            }
            Interval { lo: lo.to_u128()?, hi: hi.to_u128()? }
        };
        Some(bounds)
    }

    pub(super) fn reduce_checked(
        &mut self,
        info: &MatchExternInfo<'db>,
        statements: &mut Vec<Statement<'db>>,
    ) -> Option<BlockEnd<'db>> {
        let db = self.db;
        let [lhs, rhs] = info.inputs.as_slice() else { return None };
        let [success, _] = info.arms.as_slice() else { return None };
        let &[output] = success.var_ids.as_slice() else { return None };
        let ty = self.variables[output].ty;
        let range = self.type_value_ranges.get(&ty)?;
        if !range.min.is_zero()
            || self.variables[lhs.var_id].ty != ty
            || self.variables[rhs.var_id].ty != ty
            || (!self.widened_from.contains_key(&lhs.var_id)
                && !self.widened_from.contains_key(&rhs.var_id)
                && self.as_int(lhs.var_id).is_none())
        {
            return None;
        }
        let (id, _) = info.function.get_extern(db)?;
        let (op, helper, name) = if self.uadd_fns.contains(&id) {
            (Operation::Add, "AddHelper", "bounded_int_add")
        } else if self.usub_fns.contains(&id) {
            (Operation::Sub, "SubHelper", "bounded_int_sub")
        } else {
            return None;
        };
        let mut a = self.operand(*lhs)?;
        let mut b = self.operand(*rhs)?;
        // Sierra accepts an immediate only in the second position. SSA operands
        // have already been evaluated, so swapping them cannot reorder effects.
        if op == Operation::Add && a.source.is_none() {
            std::mem::swap(&mut a, &mut b);
        }
        if (a.source.is_none() && b.source.is_none()) || (b.source.is_none() && b.bounds.hi == 0) {
            return None;
        }
        let result = select(Target::SIERRA, op, a.bounds, b.bounds, range.max.to_u128()?)?;
        let narrow = bounded_int_ty(db, result.lo.into(), result.hi.into());
        let module = ModuleHelper::core(db).submodule("internal").submodule("bounded_int");
        let trait_id = module.trait_id(helper);
        let item = db.trait_type_by_name(trait_id, SmolStrId::from(db, "Result")).ok()??;
        // Supply the exact associated type for this instantiation only. No new
        // user-visible impls. Sierra derives the type independently from a and b.
        let mut args = [a.ty, b.ty].map(GenericArgumentId::Type).to_vec();
        let witness = GeneratedImplLongId {
            concrete_trait: ConcreteTraitLongId { trait_id, generic_args: args.clone() }.intern(db),
            generic_params: vec![],
            impl_items: GeneratedImplItems([(item, narrow)].into()),
        }
        .intern(db);
        args.push(GenericArgumentId::Impl(ImplLongId::GeneratedImpl(witness).intern(db)));
        let function = module.function_id(name, args).lowered(db);
        let location = info.location;
        let inputs = [a, b].map(|arg| {
            arg.source.unwrap_or_else(|| {
                let var_id =
                    self.variables.alloc(Variable::with_default_context(db, arg.ty, location));
                let c = ConstValue::Int(arg.bounds.lo.into(), arg.ty).intern(db);
                statements.push(Statement::Const(StatementConst::new_flat(c, var_id)));
                VarUsage { var_id, location }
            })
        });
        let var_id = self.variables.alloc(Variable::with_default_context(db, narrow, location));
        statements.push(Statement::Call(StatementCall {
            function,
            inputs: inputs.to_vec(),
            outputs: vec![var_id],
            location,
            with_coupon: false,
            is_specialization_base_call: false,
        }));
        let src = VarUsage { var_id, location };
        self.widened_from.insert(output, src);
        let cast_args = [narrow, ty].map(GenericArgumentId::Type).to_vec();
        statements.push(Statement::Call(StatementCall {
            function: db.core_info().upcast_fn.concretize(db, cast_args).lowered(db),
            inputs: vec![src],
            outputs: vec![output],
            location,
            with_coupon: false,
            is_specialization_base_call: false,
        }));
        Some(BlockEnd::Goto(success.block_id, Default::default()))
    }
}

/// Inspect the post-forwarding SSA graph. No speculation across calls, loads or
/// effects. A witness is always either an SSA definition or a literal. A join
/// with multiple inputs cannot inherit a fact from one of its predecessors.
pub(crate) fn fold<'db>(
    db: &'db dyn salsa::Database,
    function: crate::ids::ConcreteFunctionWithBodyId<'db>,
    lowered: &mut crate::Lowered<'db>,
) {
    use crate::{BlockId, MatchInfo};
    let lib = super::priv_const_folding_info(db);
    if !lowered.blocks.iter().any(|(_, block)| {
        let BlockEnd::Match { info: MatchInfo::Extern(info) } = &block.end else { return false };
        info.function
            .get_extern(db)
            .is_some_and(|(id, _)| lib.uadd_fns.contains(&id) || lib.usub_fns.contains(&id))
    }) {
        return;
    }
    let mut ctx = ConstFoldingContext::new(db, function, &mut lowered.variables);
    let mut changed = false;
    for i in 0..lowered.blocks.len() {
        let block = &mut lowered.blocks[BlockId(i)];
        for stmt in &block.statements {
            match stmt {
                Statement::Const(c) if !c.boxed => {
                    ctx.var_info.insert(c.output, super::VarInfo::Const(c.value).into());
                }
                Statement::Call(c)
                    if c.inputs.len() == 1
                        && c.outputs.len() == 1
                        && c.function
                            .get_extern(db)
                            .is_some_and(|(id, _)| lib.upcast_fns.contains(&id)) =>
                {
                    let src =
                        ctx.widened_from.get(&c.inputs[0].var_id).copied().unwrap_or(c.inputs[0]);
                    if ctx.unsigned_interval(ctx.variables[src.var_id].ty).is_some() {
                        ctx.widened_from.insert(c.outputs[0], src);
                    }
                }
                _ => {}
            }
        }
        let BlockEnd::Match { info: MatchInfo::Extern(info) } = &mut block.end else { continue };
        let Some((id, _)) = info.function.get_extern(db) else { continue };
        let replacement = if lib.downcast_fns.get(&id) == Some(&false)
            && ctx.widened_from.contains_key(&info.inputs[0].var_id)
        {
            ctx.handle_extern_block_end(info, &mut block.statements)
        } else if lib.uadd_fns.contains(&id) || lib.usub_fns.contains(&id) {
            ctx.reduce_checked(info, &mut block.statements)
        } else {
            None
        };
        if let Some(end) = replacement {
            block.end = end;
            changed = true;
        }
    }
    if changed {
        crate::reorganize_blocks::reorganize_blocks(lowered);
    }
}
