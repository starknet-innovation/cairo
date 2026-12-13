//! Forward each decoder return to the matching continuation.
//! A caller guarding an immutable read can also reuse that read. In a
//! recursive consumer with no such guard, keep the entire decoder and
//! separately forward each arm's observed cursor.
pub(crate) mod local;

use cairo_lang_semantic::MatchArmSelector;
use cairo_lang_semantic::helper::ModuleHelper;
use salsa::Database;

use super::priv_const_folding_info;
use crate::analysis::dominator::Dominators;
use crate::analysis::forward::compute_predecessor_counts;
use crate::analysis::use_sites::UseSites;
use crate::db::LoweringGroup;
use crate::ids::{ConcreteFunctionWithBodyId, ConcreteFunctionWithBodyLongId};
use crate::inline::Mapper;
use crate::optimizations::var_renamer::VarRenamer;
use crate::reorganize_blocks::reorganize_blocks;
use crate::utils::{InliningStrategy, Rebuilder, RebuilderEx};
use crate::{
    Block, BlockEnd, BlockId, DependencyType, Lowered, LoweringStage, MatchEnumInfo,
    MatchExternInfo, MatchInfo, Statement, StatementCall, VarRemapping, VarUsage, VariableId,
};

// Bound growth independently of the number of calls in this function. The
// inliner may have rejected the helper because it counts the error exits too.
const MAX_BLOCKS: usize = 24;
const MAX_STATEMENTS: usize = 48;

struct CallerFacts {
    uses: UseSites,
    incoming: Vec<usize>,
    dom: Dominators,
}

struct Exit {
    block: BlockId,
    statement: usize,
    arm: usize,
}

struct Continuation {
    target: BlockId,
    payload: VariableId,
    observers: Vec<BlockId>,
    state: Option<VariableId>,
}

struct Plan<'db> {
    site: BlockId,
    call: StatementCall<'db>,
    callee: &'db Lowered<'db>,
    entry: BlockId,
    skip: usize,
    args: Vec<(VariableId, VarUsage<'db>)>,
    exits: Vec<Exit>,
    arms: [Continuation; 2],
}

/// A cursor is an immutable one-field wrapper destructured just before the read.
fn read<'a, 'db>(
    db: &'db dyn Database,
    block: &'a Block<'db>,
) -> Option<(VariableId, &'a MatchExternInfo<'db>)> {
    let BlockEnd::Match { info: MatchInfo::Extern(pop) } = &block.end else { return None };
    let Statement::StructDestructure(unpack) = block.statements.last()? else { return None };
    let (func, _) = pop.function.get_extern(db)?;
    let lib = priv_const_folding_info(db);
    if func != lib.array_snapshot_pop_front && func != lib.array_snapshot_pop_back {
        return None;
    }
    let [input] = pop.inputs.as_slice() else { return None };
    (unpack.outputs.as_slice() == [input.var_id]).then_some((unpack.input.var_id, pop))
}

/// Keep the recursive case to scalar reads, casts, and tag dispatch.
/// Variable-length subrecords (e.g. a nested span) use different slice
/// and gas accounting and can change externally observed ABI checkpoints.
fn scalar_reads<'db>(db: &'db dyn Database, callee: &Lowered<'db>) -> bool {
    let lib = priv_const_folding_info(db);
    let invert = ModuleHelper::core(db).extern_function_id("bool_not_impl");
    callee.blocks.iter().all(|(_, block)| {
        if let BlockEnd::Match { info: MatchInfo::Extern(test) } = &block.end {
            let Some((id, _)) = test.function.get_extern(db) else { return false };
            if id != lib.array_snapshot_pop_front
                && id != lib.array_snapshot_pop_back
                && id != lib.u128s_from_felt252
                && !lib.nz_fns.contains(&id)
                && !lib.downcast_fns.contains_key(&id)
            {
                return false;
            }
        }
        block.statements.iter().all(|s| match s {
            Statement::Call(call) => call
                .function
                .get_extern(db)
                .is_some_and(|(id, _)| id == lib.felt_sub || id == invert),
            _ => true,
        })
    })
}

/// Require a direct transfer of this state into another iteration.
/// Exclude coupon calls and the specialized entry wrappers.
fn recurs<'db>(
    db: &'db dyn Database,
    caller: ConcreteFunctionWithBodyId<'db>,
    lowered: &Lowered<'db>,
    test: &MatchEnumInfo<'db>,
    state: VariableId,
) -> bool {
    test.arms.iter().any(|arm| {
        lowered.blocks[arm.block_id].statements.iter().any(|s| {
            let Statement::Call(call) = s else { return false };
            !call.with_coupon
                && !call.is_specialization_base_call
                && call.inputs.iter().any(|arg| arg.var_id == state)
                && call.function.body(db).ok().flatten() == Some(caller)
        })
    })
}

fn plan<'db>(
    db: &'db dyn Database,
    caller: ConcreteFunctionWithBodyId<'db>,
    lowered: &Lowered<'db>,
    id: BlockId,
    guard: Option<(VariableId, &MatchExternInfo<'db>)>,
    facts: &mut Option<CallerFacts>,
) -> Option<Plan<'db>> {
    let site = &lowered.blocks[id];
    let [Statement::Call(call)] = site.statements.as_slice() else { return None };
    let [input] = call.inputs.as_slice() else { return None };
    let &[state, tag] = call.outputs.as_slice() else { return None };
    let BlockEnd::Match { info: MatchInfo::Enum(test) } = &site.end else { return None };
    let cursor = input.var_id;
    if guard.is_some_and(|(input, _)| input != cursor)
        || call.with_coupon
        || call.is_specialization_base_call
        || test.input.var_id != tag
        || test.arms.len() != 2
        || lowered.variables[cursor].ty != lowered.variables[state].ty
        || lowered.variables[state].info.copyable.is_err()
        || lowered.variables[state].info.droppable.is_err()
    {
        return None;
    }
    if guard.is_none() && !recurs(db, caller, lowered, test, state) {
        return None;
    }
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
    let root = callee.blocks.root_block().ok()?;
    let (param, first) = read(db, root)?;
    // Allow the larger multi-exit shape only when a recursive consumer
    // can avoid a call, a returned enum and a match on each iteration.
    let budget = if guard.is_some() { 1 } else { 2 };
    if callee.parameters.as_slice() != [param]
        || root.statements.len() != 1
        || callee.variables[param].ty != lowered.variables[cursor].ty
        || callee.blocks.len() > budget * MAX_BLOCKS
        || (guard.is_none() && !scalar_reads(db, callee))
        // Admit only leaf bodies. Do not expose another unsized call tree
        // or copy a specialized wrapper during the late cleanup.
        || callee.blocks.iter().any(|(_, b)| {
            b.statements.iter().any(|s| {
                matches!(s, Statement::Call(c)
                    if c.function.get_extern(db).is_none() || c.with_coupon || c.is_specialization_base_call)
            })
        })
        || callee.blocks.iter().map(|(_, b)| b.statements.len()).sum::<usize>() > budget * MAX_STATEMENTS
    {
        return None;
    }
    let mut args = Vec::new();
    let mut entry = BlockId(0);
    if let Some((_, prev)) = guard {
        let [hit, _] = prev.arms.as_slice() else { return None };
        let [success, _] = first.arms.as_slice() else { return None };
        if hit.block_id != id
            || prev.function != first.function
            || hit.arm_selector != success.arm_selector
            || hit.var_ids.len() != 2
            || success.var_ids.len() != 2
            || compute_predecessor_counts(callee)[success.block_id.0] != 1
        {
            return None;
        }
        // Bypass only the identical projection and immutable pop.
        for (&src, &dst) in hit.var_ids.iter().zip(&success.var_ids) {
            let v = &lowered.variables[src];
            if v.ty != callee.variables[dst].ty || v.info.copyable.is_err() {
                return None;
            }
            args.push((dst, VarUsage { var_id: src, location: prev.location }));
        }
        entry = success.block_id;
    }
    let facts = facts.get_or_insert_with(|| CallerFacts {
        uses: UseSites::analyze(lowered),
        incoming: compute_predecessor_counts(lowered),
        dom: Dominators::analyze(lowered),
    });
    let inner_uses = UseSites::analyze(callee);
    if facts.incoming[id.0] != 1
        || facts.uses.use_count(tag) != 1
        || inner_uses.use_count(first.inputs[0].var_id) != 1
    {
        return None;
    }
    let (exits, arms) = plan_exits(lowered, callee, test, state, facts, &inner_uses)?;
    if guard.is_some() && (exits.len() != 2 || arms.iter().all(|e| !e.observers.is_empty())) {
        return None;
    }
    Some(Plan {
        site: id,
        call: call.clone(),
        callee,
        entry,
        skip: usize::from(guard.is_some()),
        args,
        exits,
        arms,
    })
}

/// Each use must be dominated by exactly one arm. A use after the
/// continuations join would need a new phi and rejects this plan.
fn plan_exits<'db>(
    lowered: &Lowered<'db>,
    callee: &Lowered<'db>,
    test: &MatchEnumInfo<'db>,
    state: VariableId,
    facts: &CallerFacts,
    inner_uses: &UseSites,
) -> Option<(Vec<Exit>, [Continuation; 2])> {
    let [left, right] = test.arms.as_slice() else { return None };
    if left.block_id == right.block_id {
        return None;
    }
    let make = |i: usize| {
        let arm = &test.arms[i];
        let &[payload] = arm.var_ids.as_slice() else { return None };
        if facts.incoming[arm.block_id.0] != 1 {
            return None;
        }
        Some(Continuation { target: arm.block_id, payload, observers: vec![], state: None })
    };
    let mut arms = [make(0)?, make(1)?];

    let tag = test.input.var_id;
    let mut exits = Vec::<Exit>::new();
    for (id, body) in callee.blocks.iter() {
        let BlockEnd::Return(values, _) = &body.end else { continue };
        let [returned, variant] = values.as_slice() else { return None };
        let (statement, construct) =
            body.statements.iter().enumerate().rev().find_map(|(i, stmt)| {
                if let Statement::EnumConstruct(c) = stmt
                    && c.output == variant.var_id
                {
                    Some((i, c))
                } else {
                    None
                }
            })?;
        let index = test.arms.iter().position(
            |arm| matches!(arm.arm_selector, MatchArmSelector::VariantId(v) if v == construct.variant),
        )?;
        let payload = arms[index].payload;
        if callee.variables[returned.var_id].ty != lowered.variables[state].ty
            || callee.variables[variant.var_id].ty != lowered.variables[tag].ty
            || callee.variables[construct.input.var_id].ty != lowered.variables[payload].ty
            || inner_uses.use_count(construct.output) != 1
        {
            return None;
        }
        exits.push(Exit { block: id, statement, arm: index });
    }
    if (0..2).any(|i| !exits.iter().any(|e| e.arm == i)) {
        return None;
    }
    for (loc, _) in facts.uses.use_locs(state) {
        let [left, right] = &mut arms;
        let b = loc.block();
        let exit = match (facts.dom.dominates(left.target, b), facts.dom.dominates(right.target, b))
        {
            (true, false) => left,
            (false, true) => right,
            _ => return None,
        };
        // UseSites records statement inputs in block order.
        if exit.observers.last() != Some(&b) {
            exit.observers.push(b);
        }
    }
    Some((exits, arms))
}

/// Optimize at most one site. Plan on the original graph before allocating
/// variables or changing control flow.
pub(crate) fn fold<'db>(
    db: &'db dyn Database,
    caller: ConcreteFunctionWithBodyId<'db>,
    lowered: &mut Lowered<'db>,
) -> bool {
    if lowered.blocks.len() < 4
        || !matches!(db.optimizations().inlining_strategy(), InliningStrategy::Default)
    {
        return false;
    }
    let mut facts = None;
    // Prefer sharing an existing read over cloning a complete decoder.
    let picked = lowered
        .blocks
        .iter()
        .find_map(|(_, block)| {
            let guard = read(db, block)?;
            let [hit, _] = guard.1.arms.as_slice() else { return None };
            plan(db, caller, lowered, hit.block_id, Some(guard), &mut facts)
        })
        .or_else(|| {
            lowered
                .blocks
                .iter()
                .find_map(|(id, _)| plan(db, caller, lowered, id, None, &mut facts))
        });
    let Some(mut p) = picked else {
        return false;
    };
    let state = p.call.outputs[0];
    let mut original = Some(state);
    for exit in &mut p.arms {
        if exit.observers.is_empty() {
            continue;
        }
        if let Some(first) = original.take() {
            exit.state = Some(first);
        } else {
            // The old cursor had one definition before the match.
            // Independent continuations must not define the same SSA ID.
            let fresh = lowered.variables.alloc(lowered.variables[state].clone());
            let mut renamer = VarRenamer::default();
            renamer.renamed_vars.insert(state, fresh);
            for &b in &exit.observers {
                lowered.blocks[b] = renamer.rebuild_block(&lowered.blocks[b]);
            }
            exit.state = Some(fresh);
        }
    }
    let mut mapper =
        Mapper::new(db, &mut lowered.variables, p.callee, p.call, lowered.blocks.len() - p.skip);
    let mut remap = VarRemapping::default();
    for (dst, src) in p.args {
        remap.insert(mapper.map_var_id(dst), src);
    }
    lowered.blocks[p.site].statements.clear();
    lowered.blocks[p.site].end = BlockEnd::Goto(mapper.map_block_id(p.entry), remap);
    for (id, b) in p.callee.blocks.iter().skip(p.skip) {
        let mut rebuilt = mapper.rebuild_block(b);
        if let Some(exit) = p.exits.iter().find(|e| e.block == id) {
            let Statement::EnumConstruct(c) = rebuilt.statements.remove(exit.statement) else {
                unreachable!()
            };
            let BlockEnd::Goto(_, args) = &rebuilt.end else { unreachable!() };
            let mut out = VarRemapping::default();
            let arm = &p.arms[exit.arm];
            out.insert(arm.payload, c.input);
            if let Some(dst) = arm.state {
                out.insert(dst, args[&state]);
            }
            rebuilt.end = BlockEnd::Goto(arm.target, out);
        }
        let inserted = lowered.blocks.push(rebuilt);
        debug_assert_eq!(inserted, mapper.map_block_id(id));
    }
    reorganize_blocks(lowered);
    true
}
