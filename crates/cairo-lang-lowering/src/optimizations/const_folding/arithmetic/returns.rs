//! Retain a real typed witness across an internal return. The private
//! variant has exactly the base's effects, inputs and extra returns.
//! Only its last result and the immediately following upcast differ.
use cairo_lang_semantic::corelib::bounded_int_ty;
use cairo_lang_semantic::items::constant::ConstValue;
use cairo_lang_utils::Intern;
use salsa::Database;

use super::{ConstFoldingContext, Demand, Interval, Target, field, merge, observe};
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
) -> Option<(VariableId, VariableId, Vec<Statement<'db>>)> {
    let db = ctx.db;
    if call.with_coupon || call.is_specialization_base_call {
        return None;
    }
    let base = call.function.body(db).ok()??;
    let &out = call.outputs.last()?;
    let wide = ctx.variables[out].ty;
    if base == ctx.caller_function
        || !matches!(base.long(db), ConcreteFunctionWithBodyLongId::Semantic(_))
        || (wide != ctx.felt252 && ctx.unsigned_interval(wide).is_none())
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
    ctx.widened_from.insert(out, source);
    Some((out, var_id, vec![Statement::Call(replacement), merge::upcast(ctx, source, wide, out)]))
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
    let mut exits = Vec::new();
    for i in 0..body.blocks.len() {
        let id = BlockId(i);
        merges.analyze(&mut ctx, &body.blocks, id, &mut demand, None);
        let block = &body.blocks[id];
        observe(&mut ctx, &block.statements, &mut fields, None, &mut demand);
        match &block.end {
            BlockEnd::Return(values, _) => {
                let &last = values.last()?;
                if values.len() != original.signature.extra_rets.len() + 1
                    || ctx.variables[last.var_id].ty != wide
                {
                    return None;
                }
                let operand = ctx.operand(last)?;
                if operand.ty == wide {
                    return None;
                }
                exits.push((id, operand));
            }
            BlockEnd::Goto(..) | BlockEnd::Match { .. } => {}
            BlockEnd::Panic(_) | BlockEnd::NotSet => return None,
        }
    }
    let ranges = exits.iter().map(|(_, x)| x.bounds);
    // Even the entire u128 interval strictly refines a field element.
    let bounds = if wide == ctx.felt252 {
        Interval::hull(ranges)?
    } else {
        Interval::merge(ranges, ctx.unsigned_interval(wide)?)?
    };
    let first = exits.first()?.1.ty;
    let ty = if exits.iter().all(|(_, x)| x.ty == first) {
        first
    } else {
        bounded_int_ty(db, bounds.lo.into(), bounds.hi.into())
    };
    if ctx.unsigned_interval(ty)? != bounds {
        return None;
    }
    for (id, operand) in exits {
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
                    let value = ConstValue::Int(operand.bounds.lo.into(), ty).intern(db);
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
