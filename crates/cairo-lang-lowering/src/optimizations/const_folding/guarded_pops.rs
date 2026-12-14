//! Span::is_empty drops both outputs of a checked snapshot pop.
//! The next operation often pops the same input again. A front and a
//! back pop agree on emptiness. Keep the first empty arm and the second
//! operation's direction and success arm. Neither moved nor duplicated
//! work is allowed between these two decisions.
use salsa::Database;

use super::priv_const_folding_info;
use crate::analysis::forward::compute_predecessor_counts;
use crate::analysis::use_sites::UseSites;
use crate::optimizations::OptimizationTarget;
use crate::reorganize_blocks::reorganize_blocks;
use crate::{Block, BlockEnd, BlockId, Lowered, MatchExternInfo, MatchInfo};

fn branch<'a, 'db>(block: &'a Block<'db>) -> Option<&'a MatchExternInfo<'db>> {
    let BlockEnd::Match { info: MatchInfo::Extern(info) } = &block.end else { return None };
    Some(info)
}

fn next<'db>(
    db: &'db dyn Database,
    lowered: &Lowered<'db>,
    site: BlockId,
    target: OptimizationTarget,
    facts: &mut Option<(Vec<usize>, UseSites)>,
) -> Option<BlockId> {
    let first = branch(&lowered.blocks[site])?;
    let [input] = first.inputs.as_slice() else { return None };
    let [yes, no] = first.arms.as_slice() else { return None };
    let &[rest, item] = yes.var_ids.as_slice() else { return None };
    let &[empty] = no.var_ids.as_slice() else { return None };
    let body = &lowered.blocks[yes.block_id];
    if !body.statements.is_empty() {
        return None;
    }
    let second = branch(body)?;
    let [again] = second.inputs.as_slice() else { return None };
    if again.var_id != input.var_id {
        return None;
    }
    let [success, failure] = second.arms.as_slice() else { return None };
    let &[out, value] = success.var_ids.as_slice() else { return None };
    let &[same] = failure.var_ids.as_slice() else { return None };
    let lib = priv_const_folding_info(db);
    let supported = |op| {
        (target.cursor_pop && op == lib.array_snapshot_pop_front)
            || (target.cursor_pop_back && op == lib.array_snapshot_pop_back)
    };
    let (check, args) = first.function.get_extern(db)?;
    let (pop, types) = second.function.get_extern(db)?;
    let vars = &lowered.variables;
    if !supported(check)
        || !supported(pop)
        || args != types
        || vars[item].ty != vars[value].ty
        || [rest, empty, out, same].iter().any(|id| vars[*id].ty != vars[input.var_id].ty)
    {
        return None;
    }
    // Both operations are already present in the original program and
    // use the same exact snapshot. No length conversion, arithmetic or
    // substitution of updated cursors is required.
    let (incoming, uses) = facts
        .get_or_insert_with(|| (compute_predecessor_counts(lowered), UseSites::analyze(lowered)));
    (incoming[yes.block_id.0] == 1 && uses.use_count(rest) == 0 && uses.use_count(item) == 0)
        .then_some(yes.block_id)
}

pub(crate) fn fold<'db>(db: &'db dyn Database, lowered: &mut Lowered<'db>) {
    let target = OptimizationTarget::get(db);
    if (!target.cursor_pop && !target.cursor_pop_back) || lowered.blocks.len() < 4 {
        return;
    }
    let mut facts = None;
    let mut plan = None;
    for (id, _) in lowered.blocks.iter() {
        if let Some(child) = next(db, lowered, id, target, &mut facts) {
            let links = plan.get_or_insert_with(|| vec![(None, false); lowered.blocks.len()]);
            links[id.0].0 = Some(child);
            links[child.0].1 = true;
        }
    }
    let Some(links) = plan else { return };
    // Each interior block has exactly one predecessor. Traverse each
    // chain once, independent of the layout of the lowered blocks.
    for (entry, &(child, interior)) in links.iter().enumerate() {
        let (Some(mut end), false) = (child, interior) else { continue };
        while let Some(next) = links[end.0].0 {
            end = next
        }
        let pop = branch(&lowered.blocks[end]).unwrap();
        let (function, yes) = (pop.function, pop.arms[0].clone());
        let BlockEnd::Match { info: MatchInfo::Extern(guard) } =
            &mut lowered.blocks[BlockId(entry)].end
        else {
            unreachable!()
        };
        guard.function = function;
        guard.arms[0] = yes;
    }
    reorganize_blocks(lowered);
}
