//! Fuse a guarded immutable cursor with a decoder and an immediate result match.
//! The decoder must first test exactly the same snapshot as the caller. Route
//! its unique return for each variant to the corresponding continuation.
use cairo_lang_semantic::MatchArmSelector;
use salsa::Database;

use super::priv_const_folding_info;
use crate::analysis::dominator::Dominators;
use crate::analysis::forward::compute_predecessor_counts;
use crate::analysis::use_sites::UseSites;
use crate::db::LoweringGroup;
use crate::ids::{ConcreteFunctionWithBodyId, ConcreteFunctionWithBodyLongId};
use crate::inline::Mapper;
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
    target: BlockId,
    payload: VariableId,
    live: bool,
}

struct Plan<'db> {
    site: BlockId,
    call: StatementCall<'db>,
    callee: &'db Lowered<'db>,
    entry: BlockId,
    args: Vec<(VariableId, VarUsage<'db>)>,
    exits: Vec<Exit>,
}

/// A cursor is an immutable one-field wrapper destructured just before the read.
fn read<'a, 'db>(block: &'a Block<'db>) -> Option<(VariableId, &'a MatchExternInfo<'db>)> {
    let BlockEnd::Match { info: MatchInfo::Extern(pop) } = &block.end else { return None };
    let Statement::StructDestructure(unpack) = block.statements.last()? else { return None };
    let [input] = pop.inputs.as_slice() else { return None };
    (unpack.outputs.as_slice() == [input.var_id]).then_some((unpack.input.var_id, pop))
}

fn plan<'db>(
    db: &'db dyn Database,
    caller: ConcreteFunctionWithBodyId<'db>,
    lowered: &Lowered<'db>,
    block: &Block<'db>,
    facts: &mut Option<CallerFacts>,
) -> Option<Plan<'db>> {
    let (cursor, prev) = read(block)?;
    let (func, _) = prev.function.get_extern(db)?;
    let lib = priv_const_folding_info(db);
    if func != lib.array_snapshot_pop_front && func != lib.array_snapshot_pop_back {
        return None;
    }
    let [hit, _] = prev.arms.as_slice() else { return None };
    let site = &lowered.blocks[hit.block_id];
    let [Statement::Call(call)] = site.statements.as_slice() else { return None };
    let [input] = call.inputs.as_slice() else { return None };
    let &[state, tag] = call.outputs.as_slice() else { return None };
    let BlockEnd::Match { info: MatchInfo::Enum(test) } = &site.end else { return None };
    if call.with_coupon
        || call.is_specialization_base_call
        || input.var_id != cursor
        || test.input.var_id != tag
        || test.arms.len() != 2
        || lowered.variables[cursor].ty != lowered.variables[state].ty
        || lowered.variables[state].info.copyable.is_err()
        || lowered.variables[state].info.droppable.is_err()
    {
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
    let (param, first) = read(root)?;
    let [success, _] = first.arms.as_slice() else { return None };
    if callee.parameters.as_slice() != [param]
        || root.statements.len() != 1
        || callee.variables[param].ty != lowered.variables[cursor].ty
        || first.function != prev.function
        || hit.arm_selector != success.arm_selector
        || hit.var_ids.len() != 2
        || success.var_ids.len() != 2
        || callee.blocks.len() > MAX_BLOCKS
        // Admit only leaf bodies. Do not expose another unsized call tree
        // or copy a specialized wrapper during the late cleanup.
        || callee.blocks.iter().any(|(_, b)| {
            b.statements.iter().any(|s| {
                matches!(s, Statement::Call(c)
                    if c.function.get_extern(db).is_none() || c.with_coupon || c.is_specialization_base_call)
            })
        })
        || callee.blocks.iter().map(|(_, b)| b.statements.len()).sum::<usize>() > MAX_STATEMENTS
    {
        return None;
    }
    // Only the pure pop and its single-field projection are bypassed. The
    // caller already has the resulting cursor and the box for this element.
    let mut args = Vec::new();
    for (&src, &dst) in hit.var_ids.iter().zip(&success.var_ids) {
        let v = &lowered.variables[src];
        if v.ty != callee.variables[dst].ty || v.info.copyable.is_err() {
            return None;
        }
        args.push((dst, VarUsage { var_id: src, location: prev.location }));
    }
    let facts = facts.get_or_insert_with(|| CallerFacts {
        uses: UseSites::analyze(lowered),
        incoming: compute_predecessor_counts(lowered),
        dom: Dominators::analyze(lowered),
    });
    let inner_uses = UseSites::analyze(callee);
    if facts.incoming[hit.block_id.0] != 1
        || facts.uses.use_count(tag) != 1
        || inner_uses.use_count(first.inputs[0].var_id) != 1
        || compute_predecessor_counts(callee)[success.block_id.0] != 1
    {
        return None;
    }
    let exits = plan_exits(lowered, callee, test, state, facts, &inner_uses)?;
    Some(Plan {
        site: hit.block_id,
        call: call.clone(),
        callee,
        entry: success.block_id,
        args,
        exits,
    })
}

/// One static construction per distinct arm. The returned cursor must be
/// dead or used only below one arm. This lets exactly one edge define the
/// caller's SSA cursor, even for an observed partial read on failure.
fn plan_exits<'db>(
    lowered: &Lowered<'db>,
    callee: &Lowered<'db>,
    test: &MatchEnumInfo<'db>,
    state: VariableId,
    facts: &CallerFacts,
    inner_uses: &UseSites,
) -> Option<Vec<Exit>> {
    let tag = test.input.var_id;
    let mut exits = Vec::<Exit>::new();
    let mut assigned = facts.uses.use_count(state) == 0;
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
        let arm = test.arms.iter().find(
            |arm| matches!(arm.arm_selector, MatchArmSelector::VariantId(v) if v == construct.variant),
        )?;
        let &[payload] = arm.var_ids.as_slice() else { return None };
        if facts.incoming[arm.block_id.0] != 1
            || exits.iter().any(|e| e.target == arm.block_id)
            || callee.variables[returned.var_id].ty != lowered.variables[state].ty
            || callee.variables[variant.var_id].ty != lowered.variables[tag].ty
            || callee.variables[construct.input.var_id].ty != lowered.variables[payload].ty
            || inner_uses.use_count(construct.output) != 1
        {
            return None;
        }
        let live = !assigned
            && facts
                .uses
                .use_locs(state)
                .all(|(loc, _)| facts.dom.dominates(arm.block_id, loc.block()));
        assigned |= live;
        exits.push(Exit { block: id, statement, target: arm.block_id, payload, live });
    }
    if !assigned || exits.len() != test.arms.len() {
        return None;
    }
    Some(exits)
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
    let Some(p) = lowered.blocks.iter().find_map(|(_, b)| plan(db, caller, lowered, b, &mut facts))
    else {
        return false;
    };
    let state = p.call.outputs[0];
    // Reuse the ordinary inline renamer. Block zero is the redundant
    // guard, so map callee block one to the first appended block.
    let mut mapper =
        Mapper::new(db, &mut lowered.variables, p.callee, p.call, lowered.blocks.len() - 1);
    let mut remap = VarRemapping::default();
    for (dst, src) in p.args {
        remap.insert(mapper.map_var_id(dst), src);
    }
    lowered.blocks[p.site].statements.clear();
    lowered.blocks[p.site].end = BlockEnd::Goto(mapper.map_block_id(p.entry), remap);
    for (id, b) in p.callee.blocks.iter().skip(1) {
        let mut rebuilt = mapper.rebuild_block(b);
        if let Some(exit) = p.exits.iter().find(|e| e.block == id) {
            let Statement::EnumConstruct(c) = rebuilt.statements.remove(exit.statement) else {
                unreachable!()
            };
            let BlockEnd::Goto(_, args) = &rebuilt.end else { unreachable!() };
            let mut out = VarRemapping::default();
            out.insert(exit.payload, c.input);
            if exit.live {
                out.insert(state, args[&state]);
            }
            rebuilt.end = BlockEnd::Goto(exit.target, out);
        }
        let inserted = lowered.blocks.push(rebuilt);
        debug_assert_eq!(inserted, mapper.map_block_id(id));
    }
    reorganize_blocks(lowered);
    true
}
