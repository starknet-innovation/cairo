//! A successful slice exposes its exact requested length. A split into
//! [0, n) and [n, len) additionally proves len >= n on the first hit.
//! Elide only unused projections. The original failing edge owns the
//! panic or cursor update, independently of any later failures.
use cairo_lang_semantic::helper::ModuleHelper;
use cairo_lang_semantic::{MatchArmSelector, corelib};
use num_traits::Zero;
use salsa::Database;

use super::priv_const_folding_info;
use crate::analysis::forward::compute_predecessor_counts;
use crate::analysis::use_sites::UseSites;
use crate::ids::SemanticFunctionIdEx;
use crate::optimizations::OptimizationTarget;
use crate::optimizations::var_renamer::VarRenamer;
use crate::reorganize_blocks::reorganize_blocks;
use crate::utils::RebuilderEx;
use crate::{
    Block, BlockEnd, BlockId, Lowered, MatchArm, MatchExternInfo, MatchInfo, Statement, VariableId,
};

fn branch<'a, 'db>(block: &'a Block<'db>) -> Option<&'a MatchExternInfo<'db>> {
    let BlockEnd::Match { info: MatchInfo::Extern(info) } = &block.end else { return None };
    Some(info)
}

fn measure<'db>(db: &'db dyn Database, stmt: &Statement<'db>) -> Option<(VariableId, VariableId)> {
    let Statement::Call(call) = stmt else { return None };
    let [src] = call.inputs.as_slice() else { return None };
    let &[out] = call.outputs.as_slice() else { return None };
    (!call.with_coupon
        && !call.is_specialization_base_call
        && call.function.get_extern(db)?.0 == priv_const_folding_info(db).array_len)
        .then_some((src.var_id, out))
}

enum Edit {
    Test { measure: BlockId, full: BlockId, partial: BlockId },
    Prefix { measure: BlockId, resume: BlockId, front: VariableId, width: VariableId },
    Suffix { prefix: BlockId, measure: BlockId, failure: BlockId },
}

/// An unused snapshot pop distinguishes exactly an empty from a nonempty
/// suffix. Do not bypass any observer, including the residual empty view.
fn emptiness<'db>(
    db: &'db dyn Database,
    lowered: &Lowered<'db>,
    id: BlockId,
    back: VariableId,
    incoming: &[usize],
    uses: &UseSites,
) -> Option<(BlockId, BlockId)> {
    let block = &lowered.blocks[id];
    let test = branch(block)?;
    let [input] = test.inputs.as_slice() else { return None };
    let [hit, miss] = test.arms.as_slice() else { return None };
    let lib = priv_const_folding_info(db);
    let (op, _) = test.function.get_extern(db)?;
    if input.var_id != back
        || !block.statements.is_empty()
        || (op != lib.array_snapshot_pop_front && op != lib.array_snapshot_pop_back)
        || hit.var_ids.len() != 2
        || miss.var_ids.len() != 1
        || uses.use_count(back) != 1
        || !OptimizationTarget::get(db).u32_eq
    {
        return None;
    }
    for arm in &test.arms {
        if incoming[arm.block_id.0] != 1
            || arm
                .var_ids
                .iter()
                .any(|&v| uses.use_count(v) != 0 || lowered.variables[v].info.droppable.is_err())
        {
            return None;
        }
    }
    Some((miss.block_id, hit.block_id))
}

fn project<'db>(
    db: &'db dyn Database,
    lowered: &Lowered<'db>,
    id: BlockId,
    incoming: &[usize],
    uses: &UseSites,
) -> Option<Edit> {
    let prefix = branch(&lowered.blocks[id])?;
    let [source, start, n] = prefix.inputs.as_slice() else { return None };
    let [hit, miss] = prefix.arms.as_slice() else { return None };
    let &[front] = hit.var_ids.as_slice() else { return None };
    let lib = priv_const_folding_info(db);
    if prefix.function.get_extern(db)?.0 != lib.array_slice
        || incoming[hit.block_id.0] != 1
        || !miss.var_ids.is_empty()
    {
        return None;
    }
    let block = &lowered.blocks[hit.block_id];
    let [stmt] = block.statements.as_slice() else { return None };
    let (snapshot, len) = measure(db, stmt)?;
    let sub = branch(block)?;
    let [lhs, rhs] = sub.inputs.as_slice() else { return None };
    let [ok, err] = sub.arms.as_slice() else { return None };
    let &[remaining] = ok.var_ids.as_slice() else { return None };
    if snapshot != source.var_id
        || lhs.var_id != len
        || rhs.var_id != n.var_id
        || !lib.usub_fns.contains(&sub.function.get_extern(db)?.0)
        || incoming[ok.block_id.0] != 1
    {
        return None;
    }
    let suffix_block = &lowered.blocks[ok.block_id];
    if !suffix_block.statements.is_empty() {
        return None;
    }
    let suffix = branch(suffix_block)?;
    let [xs, offset, size] = suffix.inputs.as_slice() else { return None };
    let [success, _] = suffix.arms.as_slice() else { return None };
    let &[back] = success.var_ids.as_slice() else { return None };
    if suffix.function != prefix.function
        || xs.var_id != snapshot
        || offset.var_id != n.var_id
        || size.var_id != remaining
        || incoming[success.block_id.0] != 1
    {
        return None;
    }
    // Even a nonzero start proves n <= len. The only uses of len and
    // len-n must be inside the pure, now redundant suffix computation.
    if uses.use_count(back) == 0 && uses.use_count(len) == 1 && uses.use_count(remaining) == 1 {
        return Some(Edit::Prefix {
            measure: hit.block_id,
            resume: success.block_id,
            front,
            width: n.var_id,
        });
    }
    // The hit guarantees len - n is defined. It is zero precisely
    // when len == n. Keep the first check and its original miss edge.
    if uses.use_count(remaining) == 1
        && let Some((full, partial)) =
            emptiness(db, lowered, success.block_id, back, incoming, uses)
    {
        return Some(Edit::Test { measure: hit.block_id, full, partial });
    }
    // The length subtraction underflows iff a zero-based prefix fails.
    // No equality of the two failure continuations is required. Reuse
    // the original prefix failure continuation in either case.
    let &[wrapped] = err.var_ids.as_slice() else { return None };
    if uses.use_count(front) != 0
        || uses.use_count(wrapped) != 0
        || incoming[miss.block_id.0] != 1
        || incoming[err.block_id.0] != 1
    {
        return None;
    }
    let zero = lowered.blocks[id].statements.iter().any(|stmt| {
        let Statement::Const(c) = stmt else { return false };
        !c.boxed && c.output == start.var_id && c.value.to_int(db).is_some_and(Zero::is_zero)
    });
    if zero {
        return Some(Edit::Suffix { prefix: id, measure: hit.block_id, failure: miss.block_id });
    }
    None
}

pub(super) fn fold<'db>(db: &'db dyn Database, lowered: &mut Lowered<'db>) -> bool {
    let incoming = compute_predecessor_counts(lowered);
    let uses = UseSites::analyze(lowered);
    let edits: Vec<_> = lowered
        .blocks
        .iter()
        .filter_map(|(id, _)| project(db, lowered, id, &incoming, &uses))
        .collect();
    if edits.is_empty() {
        return false;
    }
    let mut rename = VarRenamer::default();
    for edit in edits {
        match edit {
            Edit::Test { measure, full, partial } => {
                let BlockEnd::Match { info: MatchInfo::Extern(sub) } =
                    &mut lowered.blocks[measure].end
                else {
                    unreachable!()
                };
                sub.function = ModuleHelper::core(db)
                    .submodule("integer")
                    .function_id("u32_eq", vec![])
                    .lowered(db);
                sub.arms = vec![
                    MatchArm {
                        arm_selector: MatchArmSelector::VariantId(corelib::false_variant(db)),
                        block_id: partial,
                        var_ids: vec![],
                    },
                    MatchArm {
                        arm_selector: MatchArmSelector::VariantId(corelib::true_variant(db)),
                        block_id: full,
                        var_ids: vec![],
                    },
                ];
            }
            Edit::Prefix { measure: test, resume, front, width } => {
                let block = &mut lowered.blocks[test];
                block.statements.clear();
                block.end = BlockEnd::Goto(resume, Default::default());
                // Reuse the prefix width only while eliminating a complete
                // tail. An isolated size query can otherwise create more
                // AP padding on a checked multi-cell slice.
                lowered.blocks[resume].statements.retain(|stmt| {
                    let Some((snapshot, out)) = measure(db, stmt) else { return true };
                    if snapshot != front {
                        return true;
                    }
                    rename.renamed_vars.insert(out, width);
                    false
                });
            }
            Edit::Suffix { prefix, measure, failure } => {
                lowered.blocks[prefix].end = BlockEnd::Goto(measure, Default::default());
                let BlockEnd::Match { info: MatchInfo::Extern(sub) } =
                    &mut lowered.blocks[measure].end
                else {
                    unreachable!()
                };
                sub.arms[1].block_id = failure;
            }
        }
    }
    if !rename.renamed_vars.is_empty() {
        for block in lowered.blocks.iter_mut() {
            *block = rename.rebuild_block(block);
        }
    }
    reorganize_blocks(lowered);
    true
}
