//! Search for a cheaper proof of a signed linear form. Prefer an existing
//! full result (handled by relations), then try one bounded operation.
//! Existing checks and effectful calls keep their original order.
use salsa::Database;

use super::{Form, Operation, Signed, Target};
use crate::analysis::dominator::Dominators;
use crate::optimizations::const_folding::priv_const_folding_info;
use crate::{BlockId, Lowered, StatementCall, VariableId};

struct Term {
    block: BlockId,
    id: VariableId,
    range: Signed,
    form: Form,
}

pub(super) struct Pair {
    pub inputs: [VariableId; 2],
    pub op: Operation,
}

/// The search budget is independent of the number of failed lookups.
/// Coefficient vectors already have a separate length limit.
#[derive(Default)]
pub(super) struct Search {
    recent: std::collections::VecDeque<Term>,
    attempts: usize,
}

impl Search {
    pub(super) fn observe<'db>(
        &mut self,
        db: &'db dyn Database,
        lowered: &Lowered<'db>,
        block: BlockId,
        call: &StatementCall<'db>,
        out: VariableId,
        form: &Form,
    ) {
        // Called only for validated bounded operations and upcasts.
        // In the latter case the operand has the same mathematical value
        // and its own, potentially much smaller, declared interval.
        let id = match call.inputs.as_slice() {
            [x] => x.var_id,
            [_, _] => out,
            _ => return,
        };
        let var = &lowered.variables[id];
        if var.info.copyable.is_err()
            || form.0.is_empty()
            || form.0.len() > 8
            || self.recent.back().is_some_and(|t| t.id == id)
        {
            return;
        }
        let Some(range) = priv_const_folding_info(db).signed_interval(db, var.ty) else { return };
        if self.recent.len() == 16 {
            self.recent.pop_front();
        }
        self.recent.push_back(Term { block, id, range, form: form.clone() });
    }

    pub(super) fn find<'db>(
        &mut self,
        db: &'db dyn Database,
        lowered: &Lowered<'db>,
        at: BlockId,
        out: VariableId,
        goal: &Form,
        dom: &mut Option<Dominators>,
    ) -> Option<Pair> {
        if goal.0.is_empty() || goal.0.len() > 16 || self.attempts >= 2048 {
            return None;
        }
        let dest = priv_const_folding_info(db).signed_interval(db, lowered.variables[out].ty)?;
        let target = Target::get(db);
        for x in self.recent.iter().rev() {
            for y in self.recent.iter().rev() {
                if self.attempts >= 2048 {
                    return None;
                }
                self.attempts += 1;
                if !dest.includes(x.range) || !dest.includes(y.range) {
                    continue;
                }
                for op in [Operation::Sub, Operation::Add] {
                    if x.range.plan(op, y.range, dest, target).is_none()
                        || x.form.clone().combine(&y.form, op == Operation::Sub).as_ref()
                            != Some(goal)
                    {
                        continue;
                    }
                    if [x, y].iter().all(|t| {
                        t.block == at
                            || dom
                                .get_or_insert_with(|| Dominators::analyze(lowered))
                                .dominates(t.block, at)
                    }) {
                        return Some(Pair { inputs: [x.id, y.id], op });
                    }
                }
            }
        }
        None
    }
}
