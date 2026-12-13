//! Fuse an unsigned bounds test and the checked read on its in-bounds edge.
//!
//! The subtraction underflows exactly when array_get succeeds. Require the
//! very same index and immutable array, with no operations in between. The
//! outer failure edge remains observable, including its original panic.
use salsa::Database;

use super::priv_const_folding_info;
use crate::analysis::forward::compute_predecessor_counts;
use crate::analysis::use_sites::UseSites;
use crate::reorganize_blocks::reorganize_blocks;
use crate::{BlockEnd, Lowered, MatchInfo, Statement};

pub(crate) fn fold<'db>(db: &'db dyn Database, lowered: &mut Lowered<'db>) {
    if lowered.blocks.len() < 4 {
        return;
    }
    let lib = priv_const_folding_info(db);
    let mut facts = None;
    let mut edits = Vec::new();
    for (id, block) in lowered.blocks.iter() {
        let BlockEnd::Match { info: MatchInfo::Extern(sub) } = &block.end else { continue };
        let [index, len] = sub.inputs.as_slice() else { continue };
        let [outside, inside] = sub.arms.as_slice() else { continue };
        let [difference] = outside.var_ids.as_slice() else { continue };
        let [wrapped] = inside.var_ids.as_slice() else { continue };
        let read = &lowered.blocks[inside.block_id];
        if !read.statements.is_empty() {
            continue;
        }
        let BlockEnd::Match { info: MatchInfo::Extern(get) } = &read.end else { continue };
        let [array, at] = get.inputs.as_slice() else { continue };
        let [hit, miss] = get.arms.as_slice() else { continue };
        if at.var_id != index.var_id
            || hit.var_ids.len() != 1
            || !miss.var_ids.is_empty()
            || !get.function.get_extern(db).is_some_and(|(f, _)| f == lib.array_get)
            || !sub.function.get_extern(db).is_some_and(|(f, _)| lib.usub_fns.contains(&f))
        {
            continue;
        }
        let Some(pos) = block.statements.iter().rposition(|stmt| {
            matches!(stmt, Statement::Call(call)
                if call.outputs.as_slice() == [len.var_id]
                && matches!(call.inputs.as_slice(), [a] if a.var_id == array.var_id)
                && call.function.get_extern(db).is_some_and(|(f, _)| f == lib.array_len))
        }) else {
            continue;
        };
        // Moving the read must neither duplicate it nor leave any difference
        // variable undefined. Assess uses on the original, reachable graph.
        let (preds, uses) = facts.get_or_insert_with(|| {
            (compute_predecessor_counts(lowered), UseSites::analyze(lowered))
        });
        if preds[inside.block_id.0] != 1
            || uses.use_count(*difference) != 0
            || uses.use_count(*wrapped) != 0
        {
            continue;
        }
        let mut fused = get.clone();
        fused.arms[1].block_id = outside.block_id;
        edits.push((id, fused, (uses.use_count(len.var_id) == 1).then_some(pos)));
    }
    if edits.is_empty() {
        return;
    }
    for (id, fused, remove) in edits {
        let block = &mut lowered.blocks[id];
        if let Some(i) = remove {
            block.statements.remove(i);
        }
        block.end = BlockEnd::Match { info: MatchInfo::Extern(fused) };
    }
    reorganize_blocks(lowered);
}

#[cfg(test)]
#[path = "indexing_test.rs"]
mod test;
