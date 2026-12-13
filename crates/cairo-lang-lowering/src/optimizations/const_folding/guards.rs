//! Eliminate a repeated scalar test only when an earlier arm dominates it.
//! Run on the topologically sorted, reachable graph after CSE. Compute all
//! rewrites on that graph before applying any of them.
use cairo_lang_utils::unordered_hash_map::UnorderedHashMap;
use salsa::Database;

use super::priv_const_folding_info;
use crate::analysis::dominator::Dominators;
use crate::reorganize_blocks::reorganize_blocks;
use crate::{BlockEnd, Lowered, MatchExternInfo, MatchInfo, VarRemapping, VarUsage};

/// Returns whether any rewritten edge identifies two SSA payloads.
pub(crate) fn fold<'db>(db: &'db dyn Database, lowered: &mut Lowered<'db>) -> bool {
    if lowered.blocks.len() < 3 {
        return false;
    }
    let lib = priv_const_folding_info(db);
    let mut previous = UnorderedHashMap::<_, Vec<&MatchExternInfo<'db>>>::default();
    let mut dominance = None;
    let mut changes = Vec::new();
    let mut forwarded = false;
    for (id, block) in lowered.blocks.iter() {
        let BlockEnd::Match { info: MatchInfo::Extern(info) } = &block.end else { continue };
        let Some((func, _)) = info.function.get_extern(db) else { continue };
        let key = match info.inputs.as_slice() {
            [x] if lib.nz_fns.contains(&func) || lib.downcast_fns.get(&func) == Some(&false) => {
                (info.function, x.var_id, None)
            }
            [x, y] if lib.eq_fns.contains(&func) => {
                let (a, b) = if x.var_id.index() < y.var_id.index() { (x, y) } else { (y, x) };
                (info.function, a.var_id, Some(b.var_id))
            }
            _ => continue,
        };
        if info.arms.len() != 2
            || info.inputs.iter().any(|v| lowered.variables[v.var_id].info.droppable.is_err())
        {
            continue;
        }
        let history = previous.entry(key).or_default();
        // Never treat the mere presence of a test before a join as evidence
        // of its outcome. The selected arm must lie on *every* incoming path.
        let found = history.iter().rev().find_map(|prior| {
            let dom = dominance.get_or_insert_with(|| Dominators::analyze(lowered));
            prior.arms.iter().zip(&info.arms).find(|(arm, _)| dom.dominates(arm.block_id, id))
        });
        let Some((proven, target)) = found else {
            history.push(info);
            continue;
        };
        if proven.arm_selector != target.arm_selector
            || proven.var_ids.len() != target.var_ids.len()
        {
            continue;
        }
        let mut remap = VarRemapping::default();
        for (&src, &dst) in proven.var_ids.iter().zip(&target.var_ids) {
            let v = &lowered.variables[src];
            if v.ty == lowered.variables[dst].ty && v.info.copyable.is_ok() {
                remap.insert(dst, VarUsage { var_id: src, location: info.location });
            }
        }
        if remap.len() == target.var_ids.len() {
            forwarded |= !remap.is_empty();
            changes.push((id, BlockEnd::Goto(target.block_id, remap)));
        }
    }
    if !changes.is_empty() {
        for (id, end) in changes {
            lowered.blocks[id].end = end;
        }
        reorganize_blocks(lowered);
    }
    forwarded
}
