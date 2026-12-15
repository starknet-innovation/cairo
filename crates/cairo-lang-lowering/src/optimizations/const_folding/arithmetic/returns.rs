//! Retain a real typed witness across an internal return. The private
//! variant has exactly the base's effects, inputs and extra returns.
//! Only its last result and the immediately following upcast differ.
use cairo_lang_semantic::TypeId;
use cairo_lang_semantic::corelib::bounded_int_ty;
use cairo_lang_semantic::items::constant::ConstValue;
use cairo_lang_utils::Intern;
use num_bigint::BigInt;
use salsa::Database;

use super::{ConstFoldingContext, Demand, Target, field, merge, observe, signed};
use crate::db::{LoweringGroup, allow_parameter_specialization};
use crate::ids::{ConcreteFunctionWithBodyId, ConcreteFunctionWithBodyLongId, SpecializedFunction};
use crate::optimizations::reorder_statements::reorder_statements;
use crate::optimizations::validate::validate;
use crate::specialization::SpecializationArg;
use crate::{
    BlockEnd, BlockId, DependencyType, Lowered, LoweringStage, Statement, StatementCall,
    StatementConst, VarUsage, Variable, VariableId,
};

/// Returning a replacement here is only a plan. Backwards demand from a
/// conversion, arithmetic operation or another return commits the call.
pub(super) fn plan<'db>(
    ctx: &mut ConstFoldingContext<'db, '_>,
    call: &StatementCall<'db>,
    signed: Option<&mut signed::Witnesses<'db>>,
) -> Option<(VariableId, VariableId, Vec<Statement<'db>>)> {
    let db = ctx.db;
    if call.with_coupon || call.is_specialization_base_call {
        return None;
    }
    let base = call.function.body(db).ok()??;
    let &out = call.outputs.last()?;
    let wide = ctx.variables[out].ty;
    let is_signed = signed::primitive(ctx, wide).is_some_and(|r| r.lo < 0);
    if base == ctx.caller_function
        || !matches!(base.long(db), ConcreteFunctionWithBodyLongId::Semantic(_))
        || (!is_signed && wide != ctx.felt252 && ctx.unsigned_interval(wide).is_none())
        || (is_signed && signed.is_none())
        || !db.optimizations().parameter_ranges()
    {
        return None;
    }
    let body = narrowed_body(db, base).as_ref()?;
    // Only depend on the size-policy switch for a real candidate.
    if !allow_parameter_specialization(db) {
        return None;
    }
    let signature = &body.signature;
    if call.inputs.len() != signature.params.len()
        || call.outputs.len() != signature.extra_rets.len() + 1
        || wide != base.signature(db, LoweringStage::PostBaseline).ok()?.return_type
        || !call
            .inputs
            .iter()
            .map(|v| ctx.variables[v.var_id].ty)
            .eq(signature.params.iter().copied())
        || !call
            .outputs
            .iter()
            .take(signature.extra_rets.len())
            .map(|&id| ctx.variables[id].ty)
            .eq(signature.extra_rets.iter().copied())
    {
        return None;
    }

    let id = SpecializedFunction {
        base,
        args: vec![SpecializationArg::NotSpecialized; call.inputs.len()],
        collection: None,
        narrow_result: true,
    }
    .intern(db);
    let variant = ConcreteFunctionWithBodyLongId::Specialized(id).intern(db);
    let mut replacement = call.clone();
    replacement.function = variant.function_id(db).ok()?;
    let location = call.location;
    let var_id =
        ctx.variables.alloc(Variable::with_default_context(db, signature.return_type, location));
    *replacement.outputs.last_mut()? = var_id;
    let source = VarUsage { var_id, location };
    if is_signed {
        let bounds = ctx.libfunc_info.signed_interval(db, signature.return_type)?;
        signed?.record(out, source, bounds);
    } else {
        ctx.widened_from.insert(out, source);
    }
    Some((out, var_id, vec![Statement::Call(replacement), merge::upcast(ctx, source, wide, out)]))
}

struct Exit<'db> {
    id: BlockId,
    source: Option<VarUsage<'db>>,
    ty: TypeId<'db>,
    lo: &'db BigInt,
    hi: &'db BigInt,
}

impl<'db> Exit<'db> {
    fn from_value(
        ctx: &ConstFoldingContext<'db, '_>,
        id: BlockId,
        value: VarUsage<'db>,
        facts: Option<&signed::Witnesses<'db>>,
    ) -> Option<Self> {
        let (source, ty) = if let Some(facts) = facts {
            let (source, bounds) = facts.edge(ctx, value)?;
            let ty = source.map_or_else(
                || bounded_int_ty(ctx.db, bounds.lo.into(), bounds.hi.into()),
                |v| ctx.variables[v.var_id].ty,
            );
            (source, ty)
        } else {
            let op = ctx.operand(value)?;
            (op.source, op.ty)
        };
        // Read the actual type again. No interval inferred by the analysis
        // can substitute for a valid source type at a function boundary.
        let (lo, hi) = ctx.libfunc_info.integer_endpoints(ctx.db, ty)?;
        if source.is_none() && lo != hi {
            return None;
        }
        Some(Self { id, source, ty, lo, hi })
    }

    /// A private return type is legitimate only for a strict refinement
    /// of the original, with every input justified by its actual type.
    fn common_type(
        ctx: &ConstFoldingContext<'db, '_>,
        wide: TypeId<'db>,
        exits: &[Self],
    ) -> Option<TypeId<'db>> {
        let db = ctx.db;
        let first = exits.first()?.ty;
        let lo = exits.iter().map(|x| x.lo).min()?;
        let hi = exits.iter().map(|x| x.hi).max()?;
        if exits.iter().any(|x| x.lo > x.hi || x.lo < lo || x.hi > hi || x.ty == wide) {
            return None;
        }
        if wide != ctx.felt252 {
            let (min, max) = ctx.libfunc_info.integer_endpoints(db, wide)?;
            if lo < min || hi > max || (lo == min && hi == max) {
                return None;
            }
        }
        let ty = if exits.iter().all(|x| x.ty == first) {
            first
        } else {
            bounded_int_ty(db, lo.clone(), hi.clone())
        };
        (ctx.libfunc_info.integer_endpoints(db, ty)? == (lo, hi)).then_some(ty)
    }
}

/// Analyze the original, optimized body once per revision. No facts about
/// a caller or its argument values are assumed. Only follow acyclic edges
/// of the earlier graph, before any result variants existed.
#[salsa::tracked(returns(ref))]
pub(crate) fn narrowed_body<'db>(
    db: &'db dyn Database,
    base: ConcreteFunctionWithBodyId<'db>,
) -> Option<Lowered<'db>> {
    if !Target::get(db).upcast
        || db.concrete_in_cycle(base, DependencyType::Call, LoweringStage::PreOptimizations).ok()?
    {
        return None;
    }
    let original = db.lowered_body(base, LoweringStage::PostBaseline).ok()?;
    let wide = original.signature.return_type;
    if original.blocks.is_empty()
        || base.signature(db, LoweringStage::Monomorphized).ok()?.return_type != wide
    {
        return None;
    }
    let mut body = original.clone();
    let mut ctx = ConstFoldingContext::new(db, base, &mut body.variables);
    let mut demand = Demand::default();
    let mut fields = field::Fields::default();
    let mut merges = merge::Merges::new(&body.blocks);
    let mut signed =
        signed::primitive(&ctx, wide).filter(|r| r.lo < 0).map(|_| signed::Witnesses::default());
    let mut exits = Vec::new();
    for i in 0..body.blocks.len() {
        let id = BlockId(i);
        merges.analyze(&mut ctx, &body.blocks, id, &mut demand, signed.as_mut());
        let block = &body.blocks[id];
        observe(&mut ctx, &block.statements, &mut fields, signed.as_mut(), &mut demand);
        match &block.end {
            BlockEnd::Return(values, _) => {
                let &last = values.last()?;
                if values.len() != original.signature.extra_rets.len() + 1
                    || ctx.variables[last.var_id].ty != wide
                {
                    return None;
                }
                exits.push(Exit::from_value(&ctx, id, last, signed.as_ref())?);
            }
            BlockEnd::Goto(..) | BlockEnd::Match { .. } => {}
            BlockEnd::Panic(_) | BlockEnd::NotSet => return None,
        }
    }
    let ty = Exit::common_type(&ctx, wide, &exits)?;
    for operand in exits {
        let id = operand.id;
        let block = &mut body.blocks[id];
        let BlockEnd::Return(values, location) = &mut block.end else { return None };
        let location = *location;
        *values.last_mut()? = match operand.source {
            Some(src) if operand.ty == ty => src,
            source => {
                let var_id = ctx.variables.alloc(Variable::with_default_context(db, ty, location));
                let stmt = if let Some(src) = source {
                    merge::upcast(&ctx, src, ty, var_id)
                } else {
                    let value = ConstValue::Int(operand.lo.clone(), ty).intern(db);
                    Statement::Const(StatementConst::new_flat(value, var_id))
                };
                block.statements.push(stmt);
                VarUsage { var_id, location }
            }
        };
    }
    body.signature.return_type = ty;
    let needed = demand.resolve(&ctx, &body.blocks);
    fields.finish(&mut body.blocks, &needed);
    merges.finish(&mut ctx, &mut body.blocks, &needed);
    reorder_statements(db, &mut body);
    validate(&body).ok()?;
    Some(body)
}
