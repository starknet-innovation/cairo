#[cfg(test)]
#[path = "reorder_statements_test.rs"]
mod test;

use std::cmp::Reverse;

use cairo_lang_defs::ids::ExternFunctionId;
use cairo_lang_utils::ordered_hash_map::OrderedHashMap;
use cairo_lang_utils::unordered_hash_map::{Entry, UnorderedHashMap};
use cairo_lang_utils::unordered_hash_set::UnorderedHashSet;
use itertools::zip_eq;
use salsa::Database;

use crate::analysis::{Analyzer, BackAnalysis, StatementLocation};
use crate::db::LoweringGroup;
use crate::{
    BlockId, Lowered, MatchInfo, Statement, StatementCall, VarRemapping, VarUsage, VariableId,
};

/// Reorder the statements in the lowering in order to move variable definitions closer to their
/// usage. Statement with no side effects and unused outputs are removed.
///
/// The list of call statements that can be moved is currently hardcoded.
///
/// Removing unnecessary remapping before this optimization will result in better code.
pub fn reorder_statements(db: &dyn Database, lowered: &mut Lowered<'_>) {
    with_arithmetic(db, lowered, false)
}

pub(super) fn with_arithmetic(
    db: &dyn Database,
    lowered: &mut Lowered<'_>,
    prune_arithmetic: bool,
) {
    if lowered.blocks.is_empty() {
        return;
    }
    let ctx = ReorderStatementsContext {
        db,
        lowered: &*lowered,
        moveable_functions: db.priv_movable_function_ids(),
        statement_to_move: vec![],
        prune_arithmetic,
    };
    let mut analysis = BackAnalysis::new(lowered, ctx);
    analysis.get_root_info();
    let ctx = analysis.analyzer;

    #[cfg(test)]
    let expected = test::reference(lowered.clone(), &ctx.statement_to_move);

    let mut changes_by_block = OrderedHashMap::<BlockId, Vec<Edit>>::default();
    for (src, opt_dst) in ctx.statement_to_move {
        changes_by_block.entry(src.0).or_default().push((src.1, None));
        if let Some(dst) = opt_dst {
            changes_by_block.entry(dst.0).or_default().push((dst.1, Some(src)));
        }
    }

    // Capture payloads from the original graph before mutating any source. Both
    // traversals of this ordered map visit blocks and insertions in the same order.
    let mut labels = Vec::new();
    let mut payloads = Vec::new();
    for (&block_id, edits) in changes_by_block.iter_mut() {
        // Stable sorting preserves analysis order for edits at the same index.
        edits.sort_by_key(|(index, _)| Reverse(*index));
        let len = lowered.blocks[block_id].statements.len();
        if unchanged(block_id, len, edits, &mut labels) {
            edits.clear();
        } else {
            payloads.extend(edits.iter().filter_map(|(_, src)| src.map(|s| lowered[s].clone())));
        }
    }

    let mut payloads = payloads.into_iter();
    let mut suffix = Vec::new();
    for (block_id, edits) in changes_by_block {
        if !edits.is_empty() {
            let statements = &mut lowered.blocks[block_id].statements;
            apply(statements, &edits, &mut suffix, |_| payloads.next().unwrap());
        }
    }
    assert!(payloads.next().is_none());
    #[cfg(test)]
    assert_eq!(*lowered, expected);
}

/// An original insertion source, or a removal at the given index.
type Edit = (usize, Option<StatementLocation>);

/// Sweep from right to left. At every edit, leave the unchanged prefix in place
/// and store the rest in reverse order. An insertion is then a push and a removal
/// a pop, including when consecutive edits have the same index.
fn sweep<T>(
    edits: &[Edit],
    suffix: &mut Vec<T>,
    mut detach: impl FnMut(usize, &mut Vec<T>),
    mut payload: impl FnMut(StatementLocation) -> T,
) {
    debug_assert!(suffix.is_empty());
    for &(index, src) in edits {
        detach(index, suffix);
        match src {
            Some(src) => suffix.push(payload(src)),
            None => {
                suffix.pop().expect("Removal must refer to an existing statement.");
            }
        }
    }
}

/// Compare original locations instead of statement values. This also catches chains
/// of definitions moved to a common destination without changing their order.
fn unchanged(
    block: BlockId,
    mut len: usize,
    edits: &[Edit],
    labels: &mut Vec<StatementLocation>,
) -> bool {
    if !edits.len().is_multiple_of(2) {
        return false;
    }
    let original_len = len;
    sweep(
        edits,
        labels,
        |index, suffix| {
            assert!(index <= len);
            suffix.extend((index..len).rev().map(|i| (block, i)));
            len = index;
        },
        |src| src,
    );
    labels.drain(..).eq((len..original_len).rev().map(|i| (block, i)))
}

fn apply<T>(
    statements: &mut Vec<T>,
    edits: &[Edit],
    suffix: &mut Vec<T>,
    payload: impl FnMut(StatementLocation) -> T,
) {
    sweep(
        edits,
        suffix,
        |index, suffix| {
            suffix.extend(statements.drain(index..).rev());
        },
        payload,
    );
    statements.extend(suffix.drain(..).rev());
}

#[derive(Clone, Default)]
pub struct ReorderStatementsInfo {
    // A mapping from var_id to a candidate location that it can be moved to.
    // If the variable is used in multiple match arms we define the next use to be
    // the match.
    next_use: UnorderedHashMap<VariableId, StatementLocation>,
}

pub struct ReorderStatementsContext<'db> {
    db: &'db dyn Database,
    lowered: &'db Lowered<'db>,
    // A list of function that can be moved.
    moveable_functions: &'db UnorderedHashSet<ExternFunctionId<'db>>,
    prune_arithmetic: bool,
    statement_to_move: Vec<(StatementLocation, Option<StatementLocation>)>,
}
impl<'db> ReorderStatementsContext<'db> {
    fn call_can_be_moved(&mut self, stmt: &StatementCall<'db>) -> bool {
        if let Some((extern_id, _)) = stmt.function.get_extern(self.db) {
            self.moveable_functions.contains(&extern_id)
        } else {
            false
        }
    }
}
impl<'db> Analyzer<'db, '_> for ReorderStatementsContext<'db> {
    type Info = ReorderStatementsInfo;

    fn visit_stmt(
        &mut self,
        info: &mut Self::Info,
        statement_location: StatementLocation,
        stmt: &Statement<'db>,
    ) {
        let mut immovable = matches!(stmt, Statement::Call(stmt) if !self.call_can_be_moved(stmt));
        let mut optional_target_location = None;
        for var_to_move in stmt.outputs() {
            let Some((block_id, index)) = info.next_use.remove(var_to_move) else { continue };
            if let Some((target_block_id, target_index)) = &mut optional_target_location {
                *target_index = std::cmp::min(*target_index, index);
                // If the output is used in multiple places we can't move their creation point.
                immovable |= target_block_id != &block_id;
            } else {
                optional_target_location = Some((block_id, index));
            }
        }
        // Removing a dead instruction does not require permission
        // to move a live one. In particular, moving a typed witness
        // can extend ranges and trigger branch padding. Keep all live
        // definitions at their current sites.
        if self.prune_arithmetic
            && immovable
            && optional_target_location.is_none()
            && let Statement::Call(call) = stmt
            && super::const_folding::total_integer(self.db, call)
        {
            immovable = false;
        }
        if immovable {
            for var_usage in stmt.inputs() {
                info.next_use.insert(var_usage.var_id, statement_location);
            }
            return;
        }

        if let Some(target_location) = optional_target_location {
            // If the statement is not removed add demand for its inputs.
            for var_usage in stmt.inputs() {
                match info.next_use.entry(var_usage.var_id) {
                    Entry::Occupied(mut e) => {
                        // Since we don't know where `e.get()` and `target_location` converge
                        // we use `statement_location` as a conservative estimate.
                        &e.insert(statement_location)
                    }
                    Entry::Vacant(e) => e.insert(target_location),
                };
            }

            self.statement_to_move.push((statement_location, Some(target_location)))
        } else if stmt
            .inputs()
            .iter()
            .all(|v| self.lowered.variables[v.var_id].info.droppable.is_ok())
        {
            // If a movable statement is unused, and all its inputs are droppable removing it is
            // valid.
            self.statement_to_move.push((statement_location, None))
        } else {
            // Statement is unused but can't be removed.
            for var_usage in stmt.inputs() {
                info.next_use.insert(var_usage.var_id, statement_location);
            }
        }
    }

    fn visit_goto(
        &mut self,
        info: &mut Self::Info,
        statement_location: StatementLocation,
        _target_block_id: BlockId,
        remapping: &VarRemapping<'db>,
    ) {
        for VarUsage { var_id, .. } in remapping.values() {
            info.next_use.insert(*var_id, statement_location);
        }
    }

    fn merge_match(
        &mut self,
        statement_location: StatementLocation,
        match_info: &MatchInfo<'db>,
        infos: impl Iterator<Item = Self::Info>,
    ) -> Self::Info {
        let mut infos = zip_eq(infos, match_info.arms()).map(|(mut info, arm)| {
            for var_id in &arm.var_ids {
                info.next_use.remove(var_id);
            }
            info
        });
        let mut info = infos.next().unwrap_or_default();
        for arm_info in infos {
            info.next_use.merge(&arm_info.next_use, |e, _| {
                *e.into_mut() = statement_location;
            });
        }

        for var_usage in match_info.inputs() {
            info.next_use.insert(var_usage.var_id, statement_location);
        }

        info
    }

    fn info_from_return(
        &mut self,
        statement_location: StatementLocation,
        vars: &[VarUsage<'db>],
    ) -> Self::Info {
        let mut info = Self::Info::default();
        for var_usage in vars {
            info.next_use.insert(var_usage.var_id, statement_location);
        }
        info
    }
}
