//! Thread an enum through a join when every variant has a unique producer
//! and the other live state is carried unchanged through a second join.
//!
//!     P_i: construct_i(x); goto M(tag, state)     P_i: goto A_i(x)
//!       M: match tag { i => A_i(y) }         ->  A_i: use y; goto D(z, state)
//!     A_i: use y; goto D(z)
//!
//! Unlike general jump threading there is no code duplication. A_i is run
//! exactly once, in its original order. Delaying the state phi until D avoids
//! assigning the same SSA destination at several different arm entries.
use cairo_lang_semantic::MatchArmSelector;
use salsa::Database;

use crate::analysis::use_sites::UseSites;
use crate::reorganize_blocks::reorganize_blocks;
use crate::{
    BlockEnd, BlockId, Lowered, MatchEnumInfo, MatchInfo, Statement, VarRemapping, VarUsage,
    VariableId,
};

struct Edge<'db> {
    pred: BlockId,
    construct: usize,
    arm: BlockId,
    payload: VariableId,
    input: VarUsage<'db>,
    state: VarRemapping<'db>,
}

fn plan<'db>(
    lowered: &Lowered<'db>,
    join: BlockId,
    info: &MatchEnumInfo<'db>,
    incoming: &[Vec<BlockId>],
    uses: &UseSites,
) -> Option<Vec<Edge<'db>>> {
    let n = info.arms.len();
    if !(2..=16).contains(&n)
        || incoming[join.0].len() != n
        || uses.use_count(info.input.var_id) != 1
    {
        return None;
    }
    let mut edges = Vec::<Edge<'db>>::with_capacity(n);
    let mut exit = None;
    for &pred in &incoming[join.0] {
        let block = &lowered.blocks[pred];
        let BlockEnd::Goto(_, args) = &block.end else { return None };
        // A ref parameter may be repacked after constructing the variant.
        let (construct, stmt) = block
            .statements
            .iter()
            .enumerate()
            .rev()
            .find(|(_, stmt)| !matches!(stmt, Statement::StructConstruct(_)))?;
        let Statement::EnumConstruct(c) = stmt else { return None };
        if args.len() < 2
            || args.get(&info.input.var_id)?.var_id != c.output
            || uses.use_count(c.output) != 1
            || lowered.variables[c.output].ty != lowered.variables[info.input.var_id].ty
        {
            return None;
        }
        let arm = info.arms.iter().find(
            |a| matches!(&a.arm_selector, MatchArmSelector::VariantId(v) if *v == c.variant),
        )?;
        let [payload] = arm.var_ids.as_slice() else { return None };
        let target = arm.block_id;
        if incoming[target.0].as_slice() != [join]
            || edges.iter().any(|e| e.arm == target)
            || lowered.variables[*payload].ty != lowered.variables[c.input.var_id].ty
        {
            return None;
        }
        let BlockEnd::Goto(dest, returned) = &lowered.blocks[target].end else { return None };
        if *exit.get_or_insert(*dest) != *dest || incoming[dest.0].len() != n {
            return None;
        }
        let mut state = VarRemapping::default();
        for (&var, &src) in args.iter() {
            if var == info.input.var_id {
                continue;
            }
            // Every path from the join to a later use goes through D.
            // An arm reading this state early needs a different transformation.
            if returned.contains_key(&var)
                || uses.use_locs(var).any(|(loc, _)| loc.block() == target)
                || lowered.variables[var].ty != lowered.variables[src.var_id].ty
            {
                return None;
            }
            state.insert(var, src);
        }
        if let Some(first) = edges.first()
            && !first.state.keys().eq(state.keys())
        {
            return None;
        }
        edges.push(Edge { pred, construct, arm: target, payload: *payload, input: c.input, state });
    }
    Some(edges)
}

fn predecessors(lowered: &Lowered<'_>) -> Vec<Vec<BlockId>> {
    let mut incoming = vec![vec![]; lowered.blocks.len()];
    for (id, b) in lowered.blocks.iter() {
        match &b.end {
            BlockEnd::Goto(to, _) => incoming[to.0].push(id),
            BlockEnd::Match { info } => {
                for arm in info.arms() {
                    incoming[arm.block_id.0].push(id);
                }
            }
            _ => {}
        }
    }
    incoming
}

pub(super) fn fold<'db>(db: &'db dyn Database, lowered: &mut Lowered<'db>) {
    if !lowered.blocks.iter().any(|(_, b)| {
        matches!(&b.end, BlockEnd::Match { info: MatchInfo::Enum(_) }) && b.statements.is_empty()
    }) {
        return;
    }
    let mut incoming = predecessors(lowered);
    let mut uses = None;
    if super::const_folding::deferred::fold(db, lowered, &incoming, &mut uses) {
        reorganize_blocks(lowered);
        incoming = predecessors(lowered);
        uses = None;
    }
    let mut used = vec![false; lowered.blocks.len()];
    let mut edits = vec![];
    for (id, b) in lowered.blocks.iter() {
        let BlockEnd::Match { info: MatchInfo::Enum(info) } = &b.end else { continue };
        if !b.statements.is_empty() || incoming[id.0].len() < 2 || used[id.0] {
            continue;
        }
        let Some(edges) = plan(
            lowered,
            id,
            info,
            &incoming,
            uses.get_or_insert_with(|| UseSites::analyze(lowered)),
        ) else {
            continue;
        };
        if edges.iter().any(|e| used[e.arm.0] || used[e.pred.0]) {
            continue;
        }
        used[id.0] = true;
        for e in edges {
            used[e.arm.0] = true;
            used[e.pred.0] = true;
            edits.push(e);
        }
    }
    if edits.is_empty() {
        return;
    }
    for e in edits {
        let from = &mut lowered.blocks[e.pred];
        from.statements.remove(e.construct);
        let mut payload = VarRemapping::default();
        payload.insert(e.payload, e.input);
        from.end = BlockEnd::Goto(e.arm, payload);
        let BlockEnd::Goto(_, out) = &mut lowered.blocks[e.arm].end else { unreachable!() };
        out.extend(e.state.remapping);
    }
    reorganize_blocks(lowered);
}

#[cfg(test)]
#[path = "enum_continuation_test.rs"]
mod test;
