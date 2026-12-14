//! Eliminate a total integer test when both arms have the same continuation.
//! Match after order propagation: folding an inner guard can make a previously
//! necessary outer comparison irrelevant.
use salsa::Database;

use super::super::ConstFoldingLibfuncInfo;
use crate::analysis::forward::compute_predecessor_counts;
use crate::analysis::use_sites::UseSites;
use crate::optimizations::validate::validate;
use crate::reorganize_blocks::reorganize_blocks;
use crate::{Block, BlockEnd, Lowered, MatchInfo, Statement, VarUsage, VariableArena, VariableId};

/// Only rename the corresponding local constructor results. Free inputs must
/// be the same SSA variables, including the order of fields and return values.
#[derive(Default)]
struct Renames(Vec<(VariableId, VariableId)>);

impl Renames {
    fn same(&self, a: VarUsage<'_>, b: VarUsage<'_>) -> bool {
        a.var_id == b.var_id || self.0.contains(&(a.var_id, b.var_id))
    }

    fn same_list(&self, a: &[VarUsage<'_>], b: &[VarUsage<'_>]) -> bool {
        a.len() == b.len() && a.iter().zip(b).all(|(&x, &y)| self.same(x, y))
    }
}

/// Compare short straight-line tails only. Never move a call or infer
/// equivalence from a type or range. A shared successor may perform effects:
/// it receives the same simultaneous substitution through either arm.
fn same_tail<'db>(vars: &VariableArena<'db>, left: &Block<'db>, right: &Block<'db>) -> bool {
    if left.statements.len() != right.statements.len() || left.statements.len() > 8 {
        return false;
    }
    let mut names = Renames::default();
    for (a, b) in left.statements.iter().zip(&right.statements) {
        let (x, y) = match (a, b) {
            (Statement::StructConstruct(x), Statement::StructConstruct(y))
                if names.same_list(&x.inputs, &y.inputs) =>
            {
                (x.output, y.output)
            }
            (Statement::EnumConstruct(x), Statement::EnumConstruct(y))
                if x.variant == y.variant && names.same(x.input, y.input) =>
            {
                (x.output, y.output)
            }
            (Statement::Const(x), Statement::Const(y))
                if !x.boxed && !y.boxed && x.value == y.value =>
            {
                (x.output, y.output)
            }
            _ => return false,
        };
        if vars[x].ty != vars[y].ty {
            return false;
        }
        names.0.push((x, y));
    }
    match (&left.end, &right.end) {
        (BlockEnd::Return(x, _), BlockEnd::Return(y, _)) => names.same_list(x, y),
        (BlockEnd::Goto(x, a), BlockEnd::Goto(y, b)) => {
            x == y
                && a.len() == b.len()
                && a.iter().all(|(dst, &v)| b.get(dst).is_some_and(|&w| names.same(v, w)))
        }
        _ => false,
    }
}

pub(super) fn fold<'db>(
    db: &'db dyn Database,
    lowered: &mut Lowered<'db>,
    lib: &ConstFoldingLibfuncInfo<'db>,
) {
    let mut preds = None;
    let mut uses = None;
    let mut changes = Vec::new();
    for (id, block) in lowered.blocks.iter() {
        let BlockEnd::Match { info: MatchInfo::Extern(info) } = &block.end else { continue };
        let [left, right] = info.arms.as_slice() else { continue };
        let [a, b] = info.inputs.as_slice() else { continue };
        if [left, right].iter().any(|arm| arm.block_id.0 <= id.0)
            || !same_tail(
                &lowered.variables,
                &lowered.blocks[left.block_id],
                &lowered.blocks[right.block_id],
            )
        {
            continue;
        }
        let Some((f, _)) = info.function.get_extern(db) else { continue };
        let eq = lib.eq_fns.contains(&f);
        if !(eq || lib.usub_fns.contains(&f) || lib.diff_fns.contains(&f)) {
            continue;
        }
        let ty = lowered.variables[a.var_id].ty;
        if [a, b].iter().any(|v| {
            let var = &lowered.variables[v.var_id];
            var.ty != ty || var.info.copyable.is_err() || var.info.droppable.is_err()
        }) {
            continue;
        }
        let predecessors = preds.get_or_insert_with(|| compute_predecessor_counts(lowered));
        if [left, right].iter().all(|arm| {
            predecessors[arm.block_id.0] == 1
                && arm.var_ids.len() == usize::from(!eq)
                && arm.var_ids.iter().all(|&v| {
                    uses.get_or_insert_with(|| UseSites::analyze(lowered)).use_count(v) == 0
                })
        }) {
            changes.push((id, left.block_id));
        }
    }
    if changes.is_empty() {
        return;
    }
    let mut proposed = lowered.clone();
    for (id, target) in changes {
        proposed.blocks[id].end = BlockEnd::Goto(target, Default::default());
    }
    reorganize_blocks(&mut proposed);
    if validate(&proposed).is_ok() {
        *lowered = proposed;
    }
}
