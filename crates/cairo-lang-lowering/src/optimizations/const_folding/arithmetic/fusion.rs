//! Delay a series of checks until the end of a monotone expression.
//! The failure edge is observable. Only skip a check if the next one
//! has the very same continuation with the same SSA arguments.
use cairo_lang_semantic::corelib::{self, CorelibSemantic, bounded_int_ty};
use cairo_lang_semantic::{GenericArgumentId, MatchArmSelector};
use num_bigint::BigInt;
use num_traits::{ToPrimitive, Zero};
use salsa::Database;

use super::super::priv_const_folding_info;
use super::{Operation, Target, bounded_function, names};
use crate::analysis::forward::compute_predecessor_counts;
use crate::analysis::use_sites::UseSites;
use crate::db::LoweringGroup;
use crate::ids::SemanticFunctionIdEx;
use crate::optimizations::validate::validate;
use crate::reorganize_blocks::reorganize_blocks;
use crate::{
    BlockEnd, BlockId, Lowered, MatchExternInfo, MatchInfo, Statement, StatementCall, VarUsage,
    Variable,
};

/// A deduplicated failure handler may have distinct empty entry blocks.
/// Mapping to the same block is insufficient if any argument differs.
fn same_failure(lowered: &Lowered<'_>, a: BlockId, b: BlockId) -> bool {
    if a == b {
        return true;
    }
    let (x, y) = (&lowered.blocks[a], &lowered.blocks[b]);
    let (BlockEnd::Goto(f, p), BlockEnd::Goto(g, q)) = (&x.end, &y.end) else {
        return false;
    };
    x.statements.is_empty()
        && y.statements.is_empty()
        && f == g
        && p.len() == q.len()
        && p.iter().all(|(dst, src)| q.get(dst).is_some_and(|v| v.var_id == src.var_id))
}

fn checked<'a, 'db>(lowered: &'a Lowered<'db>, block: BlockId) -> Option<&'a MatchExternInfo<'db>> {
    let BlockEnd::Match { info: MatchInfo::Extern(info) } = &lowered.blocks[block].end else {
        return None;
    };
    (info.inputs.len() == 2
        && info.arms.len() == 2
        && info.arms.iter().all(|a| a.var_ids.len() == 1))
    .then_some(info)
}

/// The complete interval must fit one directional downcast. In particular,
/// u128 inputs cannot be handled by this plan. Retain negative lower bounds
/// for subtraction instead of wrapping the intermediate back to unsigned.
fn bounds(op: Operation, max: u128, n: usize) -> Option<(BigInt, BigInt)> {
    let width = max.checked_mul((n as u128).checked_add(1)?)?;
    match op {
        Operation::Add => Some((0.into(), width.into())),
        Operation::Sub => Some((-BigInt::from(width - max), max.into())),
        Operation::Mul => None,
    }
}

fn fuse<'db>(
    db: &'db dyn Database,
    lowered: &mut Lowered<'db>,
    start: BlockId,
    uses: &UseSites,
    preds: &[usize],
    covered: &mut [bool],
) -> Option<()> {
    let first = checked(lowered, start)?;
    let (id, args) = first.function.get_extern(db)?;
    if !args.is_empty() || uses.use_count(first.arms[1].var_ids[0]) != 0 {
        return None;
    }
    let lib = priv_const_folding_info(db);
    let op = if lib.uadd_fns.contains(&id) {
        Operation::Add
    } else if lib.usub_fns.contains(&id) {
        Operation::Sub
    } else {
        return None;
    };
    let ty = lowered.variables[first.inputs[0].var_id].ty;
    let range = lib.type_value_ranges.get(&ty)?;
    let max = range.max.to_u128()?;
    if !range.min.is_zero() || max == u128::MAX {
        return None;
    }
    let mut terms = vec![(start, first.inputs[1])];
    let mut current = first;
    let mut block = start;
    loop {
        let ok = &current.arms[0];
        let next = ok.block_id;
        let value = ok.var_ids[0];
        if next.0 <= block.0
            || preds[next.0] != 1
            || uses.use_count(value) != 1
            || !lowered.blocks[next]
                .statements
                .iter()
                .all(|s| matches!(s,Statement::Const(c) if !c.boxed))
        {
            break;
        }
        let Some(other) = checked(lowered, next) else { break };
        if other.function != first.function
            || uses.use_count(other.arms[1].var_ids[0]) != 0
            || !same_failure(lowered, first.arms[1].block_id, other.arms[1].block_id)
        {
            break;
        }
        let rhs = if other.inputs[0].var_id == value {
            other.inputs[1]
        } else if op == Operation::Add && other.inputs[1].var_id == value {
            other.inputs[0]
        } else {
            break;
        };
        terms.push((next, rhs));
        current = other;
        block = next;
    }
    if !Target::get(db).prefers_fusion(op, terms.len()) {
        return None;
    }
    let mut end = current.clone();
    let mut lhs = first.inputs[0];
    let mut from = ty;
    let (helper, name) = names(op);
    let mut edits = Vec::with_capacity(terms.len());
    for (i, &(block, rhs)) in terms.iter().enumerate() {
        let (low, high) = bounds(op, max, i + 1)?;
        let result = bounded_int_ty(db, low, high);
        let args = [from, ty].map(GenericArgumentId::Type).to_vec();
        let function = bounded_function(db, helper, name, args, &[("Result", result)])?;
        let location = checked(lowered, block)?.location;
        let var_id = lowered.variables.alloc(Variable::with_default_context(db, result, location));
        edits.push(Statement::Call(StatementCall {
            function,
            inputs: vec![lhs, rhs],
            outputs: vec![var_id],
            location,
            with_coupon: false,
            is_specialization_base_call: false,
        }));
        lhs = VarUsage { var_id, location };
        from = result;
    }
    let args = [from, ty].map(GenericArgumentId::Type).to_vec();
    end.function = db.core_info().downcast_fn.concretize(db, args).lowered(db);
    end.inputs = vec![lhs];
    end.arms[0].arm_selector = MatchArmSelector::VariantId(corelib::option_some_variant(db, ty));
    end.arms[1].arm_selector = MatchArmSelector::VariantId(corelib::option_none_variant(db, ty));
    end.arms[1].var_ids.clear();
    let mut tail = BlockEnd::Match { info: MatchInfo::Extern(end) };
    for ((block, _), stmt) in terms.into_iter().zip(edits).rev() {
        covered[block.0] = true;
        let target = &mut lowered.blocks[block];
        target.statements.push(stmt);
        target.end = tail;
        tail = BlockEnd::Goto(block, Default::default());
    }
    Some(())
}

/// Run after block deduplication and before implicit range-check arguments.
pub(crate) fn fold<'db>(db: &'db dyn Database, lowered: &mut Lowered<'db>) {
    if db.optimizations().skip_const_folding()
        || !Target::get(db).downcast
        || lowered.blocks.len() < 5
    {
        return;
    }
    let lib = priv_const_folding_info(db);
    let starts = lowered
        .blocks
        .iter()
        .filter_map(|(b, _)| {
            let info = checked(lowered, b)?;
            let (id, _) = info.function.get_extern(db)?;
            ((lib.uadd_fns.contains(&id) || lib.usub_fns.contains(&id))
                && checked(lowered, info.arms[0].block_id)
                    .is_some_and(|next| next.function == info.function))
            .then_some(b)
        })
        .collect::<Vec<_>>();
    if starts.is_empty() {
        return;
    }
    let uses = UseSites::analyze(lowered);
    let preds = compute_predecessor_counts(lowered);
    let mut covered = vec![false; lowered.blocks.len()];
    let mut proposed = lowered.clone();
    let mut changed = false;
    for b in starts {
        if !covered[b.0] && fuse(db, &mut proposed, b, &uses, &preds, &mut covered).is_some() {
            changed = true;
        }
    }
    if changed {
        reorganize_blocks(&mut proposed);
        if validate(&proposed).is_ok() {
            *lowered = proposed;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_signed_bounds_and_policy() {
        let full = Target::SIERRA;
        let expensive = Target { max_materializations: 4, ..full };
        for op in [Operation::Add, Operation::Sub] {
            assert!(!full.prefers_fusion(op, 1));
            assert!(full.prefers_fusion(op, 2));
            assert!(!expensive.prefers_fusion(op, 12));
            assert!(!Target { downcast: false, ..full }.prefers_fusion(op, 12));
            assert!(bounds(op, u128::MAX, 2).is_none());
        }
        assert!(!Target { bounded_sub: false, ..full }.prefers_fusion(Operation::Sub, 2));
        assert!(!Target { bounded_add: false, ..full }.prefers_fusion(Operation::Add, 2));
        assert_eq!(bounds(Operation::Sub, 255, 3), Some(((-765).into(), 255.into())));
        assert_eq!(bounds(Operation::Add, 255, 3), Some((0.into(), 1020.into())));
    }
}
