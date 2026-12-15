//! A copy of an immutable cursor into a fresh array can be bypassed if its
//! only consumer takes one snapshot, then discards the owned array. Inline
//! that consumer with the original cursor, never forging a mutable alias.
use cairo_lang_semantic::{MatchArmSelector, TypeId, corelib};
use salsa::Database;

use super::priv_const_folding_info;
use crate::analysis::forward::compute_predecessor_counts;
use crate::analysis::use_sites::UseSites;
use crate::db::LoweringGroup;
use crate::ids::{
    ConcreteFunctionWithBodyId, ConcreteFunctionWithBodyLongId, SemanticFunctionIdEx,
};
use crate::inline::Mapper;
use crate::optimizations::loop_invariant::is_loop;
use crate::optimizations::trim_unused_params::trim_unused_params;
use crate::reorganize_blocks::reorganize_blocks;
use crate::utils::{InliningStrategy, RebuilderEx};
use crate::{
    Block, BlockEnd, BlockId, Lowered, LoweringStage, MatchInfo, Statement, StatementCall,
    StatementStructDestructure, VariableId,
};

fn plain(call: &StatementCall<'_>) -> bool {
    !call.with_coupon && !call.is_specialization_base_call
}

fn returns(block: &Block<'_>, value: VariableId) -> bool {
    matches!(&block.end, BlockEnd::Return(out, _) if matches!(out.as_slice(), [x] if x.var_id == value))
}

/// Match the entire successful path of a compiler-metered loop. Apart from
/// compiler gas checks, the only calls are a snapshot pop, append and
/// self recursion. No termination, cast or layout premise comes from source.
fn identity<'db>(
    db: &'db dyn Database,
    f: ConcreteFunctionWithBodyId<'db>,
    success: &MatchArmSelector<'db>,
) -> Option<TypeId<'db>> {
    if !is_loop(db, f) || !db.needs_withdraw_gas(f).ok()? {
        return None;
    }
    let body = db.lowered_body(f, LoweringStage::PostBaseline).ok()?;
    let &[src, dest] = body.parameters.as_slice() else { return None };
    let root = body.blocks.root_block().ok()?;
    let BlockEnd::Match { info: MatchInfo::Extern(gas) } = &root.end else { return None };
    let [funded, _] = gas.arms.as_slice() else { return None };
    if !root.statements.is_empty()
        || !gas.inputs.is_empty()
        || gas.function != corelib::core_withdraw_gas_fns(db)[0].lowered(db)
        || funded.arm_selector
            != MatchArmSelector::VariantId(corelib::option_some_variant(db, corelib::unit_ty(db)))
    {
        return None;
    }
    let read = &body.blocks[funded.block_id];
    let [Statement::StructDestructure(span)] = read.statements.as_slice() else { return None };
    let BlockEnd::Match { info: MatchInfo::Extern(pop) } = &read.end else { return None };
    let [some, none] = pop.arms.as_slice() else { return None };
    let &[rest, item] = some.var_ids.as_slice() else { return None };
    let &[empty] = none.var_ids.as_slice() else { return None };
    let [arg] = pop.inputs.as_slice() else { return None };
    let lib = priv_const_folding_info(db);
    if pop.function.get_extern(db)?.0 != lib.array_snapshot_pop_front
        || span.input.var_id != src
        || span.outputs.as_slice() != [arg.var_id]
        || some.arm_selector
            != MatchArmSelector::VariantId(corelib::option_some_variant(
                db,
                body.variables[item].ty,
            ))
        || none.arm_selector
            != MatchArmSelector::VariantId(corelib::option_none_variant(
                db,
                body.variables[item].ty,
            ))
    {
        return None;
    }
    let step = &body.blocks[some.block_id];
    let [
        Statement::Unbox(load),
        Statement::Desnap(x),
        Statement::Call(push),
        Statement::StructConstruct(next),
        Statement::Call(edge),
    ] = step.statements.as_slice()
    else {
        return None;
    };
    let [prev, value] = push.inputs.as_slice() else { return None };
    let &[out] = push.outputs.as_slice() else { return None };
    let [tail] = next.inputs.as_slice() else { return None };
    let [a, b] = edge.inputs.as_slice() else { return None };
    let &[res] = edge.outputs.as_slice() else { return None };
    if load.input.var_id != item
        || x.input.var_id != load.output
        || !plain(push)
        || push.function.get_extern(db)?.0 != lib.array_append
        || prev.var_id != dest
        || value.var_id != x.output
        || tail.var_id != rest
        || !plain(edge)
        || edge.function.body(db).ok()?? != f
        || a.var_id != next.output
        || b.var_id != out
        || !returns(step, res)
    {
        return None;
    }
    let done = &body.blocks[none.block_id];
    let [
        Statement::StructConstruct(end),
        Statement::StructConstruct(unit),
        Statement::StructConstruct(tuple),
        Statement::EnumConstruct(ok),
    ] = done.statements.as_slice()
    else {
        return None;
    };
    let [e] = end.inputs.as_slice() else { return None };
    let [cursor, array, result] = tuple.inputs.as_slice() else { return None };
    (e.var_id == empty
        && unit.inputs.is_empty()
        && cursor.var_id == end.output
        && array.var_id == dest
        && result.var_id == unit.output
        && ok.input.var_id == tuple.output
        && *success == MatchArmSelector::VariantId(ok.variant)
        && returns(done, ok.output))
    .then_some(body.variables[arg.var_id].ty)
}

struct Plan<'db> {
    entry: BlockId,
    ok: BlockId,
    call: StatementCall<'db>,
    callee: Lowered<'db>,
}

fn plan<'db>(
    db: &'db dyn Database,
    caller: ConcreteFunctionWithBodyId<'db>,
    body: &Lowered<'db>,
    entry: BlockId,
) -> Option<Plan<'db>> {
    let block = &body.blocks[entry];
    let [.., Statement::Call(new), Statement::Call(copy)] = block.statements.as_slice() else {
        return None;
    };
    let BlockEnd::Match { info: MatchInfo::Enum(branch) } = &block.end else { return None };
    let [src, dest] = copy.inputs.as_slice() else { return None };
    let [ok, _] = branch.arms.as_slice() else { return None };
    let &[tuple] = ok.var_ids.as_slice() else { return None };
    if !plain(new)
        || !new.inputs.is_empty()
        || new.outputs.as_slice() != [dest.var_id]
        || !plain(copy)
        || copy.outputs.as_slice() != [branch.input.var_id]
        || new.function.get_extern(db)?.0 != priv_const_folding_info(db).array_new
    {
        return None;
    }
    let next = &body.blocks[ok.block_id];
    let [Statement::StructDestructure(unpack), Statement::Call(call), ..] =
        next.statements.as_slice()
    else {
        return None;
    };
    let &[rest, owned, unit] = unpack.outputs.as_slice() else { return None };
    if !plain(call)
        || unpack.input.var_id != tuple
        || compute_predecessor_counts(body)[ok.block_id.0] != 1
    {
        return None;
    }
    let slot = call.inputs.iter().position(|arg| arg.var_id == owned)?;
    let uses = UseSites::analyze(body);
    if [dest.var_id, branch.input.var_id, tuple, owned].into_iter().any(|v| uses.use_count(v) != 1)
        || uses.use_count(rest) != 0
        || uses.use_count(unit) != 0
        || body.variables[owned].info.droppable.is_err()
        || body.variables[src.var_id].info.droppable.is_err()
    {
        return None;
    }
    let snapshot_ty = identity(db, copy.function.body(db).ok()??, &ok.arm_selector)?;
    let target = call.function.body(db).ok()??;
    let base = match target.long(db) {
        ConcreteFunctionWithBodyLongId::Specialized(s) => s.long(db).base,
        _ => target,
    };
    if target == caller || !is_loop(db, base) || db.priv_never_inline(target).ok()? {
        return None;
    }
    let callee = db.lowered_body(target, LoweringStage::PostBaseline).ok()?;
    if callee.blocks.len() > 12
        || callee.blocks.iter().map(|(_, b)| b.statements.len()).sum::<usize>() > 48
    {
        return None;
    }
    // Inline using exactly the same ABI as the trimmed caller.
    let mut callee = callee.clone();
    trim_unused_params(db, target, &mut callee).ok()?;
    let param = *callee.parameters.get(slot)?;
    if callee.parameters.len() != call.inputs.len()
        || callee.variables[param].ty != body.variables[owned].ty
    {
        return None;
    }
    let uses = UseSites::analyze(&callee);
    if uses.use_count(param) != 1 {
        return None;
    }
    for block in callee.blocks.iter_mut() {
        for stmt in &mut block.statements {
            let Statement::Snapshot(s) = stmt else { continue };
            if s.input.var_id != param {
                continue;
            }
            if uses.use_count(s.outputs[0]) != 0 || callee.variables[s.outputs[1]].ty != snapshot_ty
            {
                return None;
            }
            // The one-field source destructure in identity() witnesses the
            // snapshot type. The matching array element type follows from
            // appending the unboxed element directly, with no conversion.
            *stmt = Statement::StructDestructure(StatementStructDestructure {
                input: s.input,
                outputs: vec![s.outputs[1]],
            });
            let mut call = call.clone();
            call.inputs[slot] = *src;
            return Some(Plan { entry, ok: ok.block_id, call, callee });
        }
    }
    None
}

pub(crate) fn fold<'db>(
    db: &'db dyn Database,
    caller: ConcreteFunctionWithBodyId<'db>,
    body: &mut Lowered<'db>,
) {
    if !db.optimizations().unmetered_identity_copy_elision()
        || !matches!(db.optimizations().inlining_strategy(), InliningStrategy::Default)
    {
        return;
    }
    let Some(Plan { entry, ok, call, callee }) =
        body.blocks.iter().find_map(|(id, _)| plan(db, caller, body, id))
    else {
        return;
    };
    let offset = body.blocks.len();
    let block = &mut body.blocks[entry];
    block.statements.truncate(block.statements.len() - 2);
    block.end = BlockEnd::Goto(BlockId(offset), Default::default());
    let block = &mut body.blocks[ok];
    let statements = block.statements.split_off(2);
    let end = std::mem::replace(&mut block.end, BlockEnd::NotSet);
    let mut mapper = Mapper::new(db, &mut body.variables, &callee, call, offset);
    for (_, b) in callee.blocks.iter() {
        body.blocks.push(mapper.rebuild_block(b));
    }
    body.blocks.push(Block { statements, end });
    reorganize_blocks(body);
}

/// A local size estimate charges the caller for the entire first consumer
/// after it has been inlined. For a single use of a specialized generated
/// loop, credit the moved code up to the ordinary small-inline budget.
/// This is a profitability heuristic. The final pass rechecks every guard.
pub(crate) fn moved_weight<'db>(
    db: &'db dyn Database,
    caller: ConcreteFunctionWithBodyId<'db>,
) -> Option<isize> {
    if !db.optimizations().unmetered_identity_copy_elision()
        || !matches!(db.optimizations().inlining_strategy(), InliningStrategy::Default)
    {
        return None;
    }
    let body = db.lowered_body(caller, LoweringStage::PostBaseline).ok()?;
    if !body.blocks.iter().any(|(_, b)| {
        matches!(b.statements.as_slice(),
        [.., Statement::Call(new), Statement::Call(copy)] if new.inputs.is_empty()
        && copy.inputs.len() == 2 && new.outputs.as_slice() == [copy.inputs[1].var_id])
    }) {
        return None;
    }
    let mut body = body.clone();
    trim_unused_params(db, caller, &mut body).ok()?;
    let p = body.blocks.iter().find_map(|(id, _)| plan(db, caller, &body, id))?;
    let callee = p.call.function.body(db).ok()??;
    if !matches!(callee.long(db), ConcreteFunctionWithBodyLongId::Specialized(_))
        || body
            .blocks
            .iter()
            .flat_map(|(_, b)| &b.statements)
            .filter(|s| matches!(s, Statement::Call(c) if c.function==p.call.function))
            .count()
            != 1
    {
        return None;
    }
    let weight = db.estimate_size(callee).ok()?;
    (weight > 0 && weight <= crate::inline::DEFAULT_INLINE_SMALL_FUNCTIONS_THRESHOLD as isize)
        .then_some(weight)
}
