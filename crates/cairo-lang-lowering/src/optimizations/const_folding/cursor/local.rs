//! A scalar reader on a temporary span can shed its bounds checks after
//! inlining. All calls still use the ordinary mapper, not a codec model.
use salsa::Database;

use super::{MAX_BLOCKS, MAX_STATEMENTS, read, scalar_reads};
use crate::db::LoweringGroup;
use crate::ids::{ConcreteFunctionWithBodyId, ConcreteFunctionWithBodyLongId};
use crate::inline::Mapper;
use crate::optimizations::OptimizationTarget;
use crate::optimizations::const_folding::priv_const_folding_info;
use crate::reorganize_blocks::reorganize_blocks;
use crate::utils::{InliningStrategy, RebuilderEx};
use crate::{
    Block, BlockEnd, BlockId, DependencyType, Lowered, LoweringStage, MatchInfo, Statement,
    StatementCall, VariableId,
};

/// Recover an exact locally constructed span. This bounded search is a
/// profitability test only. Inlining keeps the complete callee body.
fn local_span<'db>(
    db: &'db dyn Database,
    prior: &[Statement<'db>],
    input: VariableId,
) -> Option<usize> {
    let mut defs = prior.iter().rev().take(64);
    let snap = defs.find_map(|stmt| {
        let Statement::StructConstruct(make) = stmt else { return None };
        let [arg] = make.inputs.as_slice() else { return None };
        (make.output == input).then_some(arg.var_id)
    })?;
    let mut cursor = defs.find_map(|stmt| {
        let Statement::Snapshot(s) = stmt else { return None };
        (s.outputs[1] == snap).then_some(s.input.var_id)
    })?;
    let lib = priv_const_folding_info(db);
    let mut length = 0;
    for stmt in defs {
        let Statement::Call(call) = stmt else { continue };
        if call.outputs.as_slice() != [cursor] {
            continue;
        }
        if call.with_coupon || call.is_specialization_base_call {
            return None;
        }
        let (op, _) = call.function.get_extern(db)?;
        if op == lib.array_new {
            return (length > 0).then_some(length);
        }
        if op != lib.array_append || length == 12 {
            return None;
        }
        let [prev, _] = call.inputs.as_slice() else { return None };
        cursor = prev.var_id;
        length += 1;
    }
    None
}

fn scalar_reader<'db>(
    db: &'db dyn Database,
    caller: ConcreteFunctionWithBodyId<'db>,
    lowered: &Lowered<'db>,
    call: &StatementCall<'db>,
    prior: &[Statement<'db>],
) -> Option<&'db Lowered<'db>> {
    let [input] = call.inputs.as_slice() else { return None };
    let &[state, _] = call.outputs.as_slice() else { return None };
    if call.with_coupon
        || call.is_specialization_base_call
        || lowered.variables[input.var_id].ty != lowered.variables[state].ty
    {
        return None;
    }
    let length = local_span(db, prior, input.var_id)?;
    let called = call.function.body(db).ok()??;
    if called == caller
        || !matches!(called.long(db), ConcreteFunctionWithBodyLongId::Semantic(_))
        || db.priv_never_inline(called).ok()?
        || db
            .concrete_in_cycle(called, DependencyType::Call, LoweringStage::PreOptimizations)
            .ok()?
    {
        return None;
    }
    let callee = db.lowered_body(called, LoweringStage::PostBaseline).ok()?;
    let (cursor, first) = read(db, callee.blocks.root_block().ok()?)?;
    if callee.parameters.as_slice() != [cursor]
        || callee.variables[cursor].ty != lowered.variables[input.var_id].ty
        || callee.blocks.len() > 2 * MAX_BLOCKS
        || callee.blocks.iter().map(|(_, b)| b.statements.len()).sum::<usize>() > 2 * MAX_STATEMENTS
        || !scalar_reads(db, callee)
    {
        return None;
    }
    let lib = priv_const_folding_info(db);
    // Require one chain on the parameter. Do not count unrelated reads
    // or sibling alternatives toward the inlining budget.
    let mut current = first.inputs[0].var_id;
    let mut reads = 0;
    for (_, block) in callee.blocks.iter() {
        let BlockEnd::Match { info: MatchInfo::Extern(info) } = &block.end else { continue };
        let (op, _) = info.function.get_extern(db)?;
        if op != lib.array_snapshot_pop_front && op != lib.array_snapshot_pop_back {
            continue;
        }
        let [arg] = info.inputs.as_slice() else { return None };
        if arg.var_id != current {
            return None;
        }
        current = *info.arms.first()?.var_ids.first()?;
        reads += 1;
    }
    (reads == length).then_some(callee)
}

/// Expose one small scalar reader for constant propagation. Preserve all
/// exits including the original partially advanced cursor on failures.
pub(crate) fn expose<'db>(
    db: &'db dyn Database,
    caller: ConcreteFunctionWithBodyId<'db>,
    lowered: &mut Lowered<'db>,
) {
    if !matches!(db.optimizations().inlining_strategy(), InliningStrategy::Default)
        || db.optimizations().skip_const_folding()
        || !OptimizationTarget::get(db).cursor_pop
    {
        return;
    }
    let plan = lowered.blocks.iter().find_map(|(id, b)| {
        b.statements.iter().enumerate().find_map(|(i, s)| {
            let Statement::Call(call) = s else { return None };
            let callee = scalar_reader(db, caller, lowered, call, &b.statements[..i])?;
            Some((id, i, callee))
        })
    });
    let Some((id, pos, callee)) = plan else { return };
    let offset = lowered.blocks.len();
    let block = &mut lowered.blocks[id];
    let tail = block.statements.split_off(pos + 1);
    let Statement::Call(call) = block.statements.pop().unwrap() else { unreachable!() };
    let end =
        std::mem::replace(&mut block.end, BlockEnd::Goto(BlockId(offset), Default::default()));
    let mut mapper = Mapper::new(db, &mut lowered.variables, callee, call, offset);
    for (_, block) in callee.blocks.iter() {
        lowered.blocks.push(mapper.rebuild_block(block));
    }
    lowered.blocks.push(Block { statements: tail, end });
    reorganize_blocks(lowered);
}
