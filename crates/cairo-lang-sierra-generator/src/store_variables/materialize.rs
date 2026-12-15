//! Share a constant's stack representation across straight-line copies.
use cairo_lang_sierra::extensions::NamedLibfunc;
use cairo_lang_sierra::extensions::duplicate::DupLibfunc;
use cairo_lang_sierra::extensions::function_call::{CouponCallLibfunc, FunctionCallLibfunc};
use cairo_lang_sierra::extensions::lib_func::{
    DeferredOutputKind, LibfuncSignature, SierraApChange,
};
use cairo_lang_sierra::ids::ConcreteLibfuncId;
use cairo_lang_sierra::program::{GenBranchInfo, GenBranchTarget, GenInvocation, GenStatement};

use super::{AddStoreVariableStatements, VarState, VariablesState};
use crate::db::SierraGenGroup;
use crate::pre_sierra::{LabelId, Statement, StatementWithLocation};

// Limit speculative work for large generated functions, even on failed searches.
const LOOKAHEAD: usize = 64;
// Checked sequences need room for both the main path and outlined cleanup
// blocks. Exceeding either search budget leaves normal materialization intact.
const CHECKED_LOOKAHEAD: usize = 512;
const EXIT_LOOKAHEAD: usize = 2048;

impl<'db> AddStoreVariableStatements<'db> {
    pub(super) fn share_constant(
        &self,
        state: &VariablesState,
        dup: &GenInvocation<LabelId<'db>>,
        following: &[StatementWithLocation<'db>],
        signature: &impl Fn(ConcreteLibfuncId) -> &'db LibfuncSignature,
    ) -> bool {
        let [input] = dup.args.as_slice() else { return false };
        let Some(VarState::Deferred { info }) = state.variables.get(input) else { return false };
        if info.kind != DeferredOutputKind::Const || self.local_variables.contains_key(input) {
            return false;
        }
        let [branch] = dup.branches.as_slice() else { return false };
        if branch.target != GenBranchTarget::Fallthrough || branch.results.len() != 2 {
            return false;
        }
        let mut live: Vec<_> = branch.results.iter().collect();
        for stmt in following.iter().take(LOOKAHEAD) {
            let Statement::Sierra(GenStatement::Invocation(inv)) = &stmt.statement else {
                return false;
            };
            let [GenBranchInfo { target: GenBranchTarget::Fallthrough, results }] =
                inv.branches.as_slice()
            else {
                return false;
            };
            let id = self.db.lookup_concrete_lib_func(&inv.libfunc_id);
            let kind = id.generic_id.0.as_str();
            if matches!(kind, FunctionCallLibfunc::STR_ID | CouponCallLibfunc::STR_ID) {
                return false;
            }
            let sig = signature(inv.libfunc_id.clone());
            if !matches!(
                sig.branch_signatures[0].ap_change,
                SierraApChange::Known { new_vars_only: true }
            ) {
                return false;
            }
            // Consume before defining, as dup(x) -> (x,y) retains the name x.
            let mut copy = false;
            for (arg, param) in inv.args.iter().zip(&sig.param_signatures) {
                let Some(i) = live.iter().position(|&v| v == arg) else { continue };
                if self.local_variables.contains_key(arg) {
                    return false;
                }
                if kind == DupLibfunc::STR_ID {
                    copy = true;
                } else if param.allow_const || param.ty != info.ty {
                    return false;
                }
                live.swap_remove(i);
            }
            if copy {
                live.extend(results);
            }
            if live.is_empty() {
                return true;
            }
        }
        false
    }
}

// A fresh immediate can also feed a sequence of checked operations. On a
// side exit the surviving name must die before the first join, call, or
// operation other than a drop. This prevents a stored alias reaching a join
// with a deferred constant, or crossing an unknown stack change.
impl<'db> AddStoreVariableStatements<'db> {
    pub(super) fn share_checked_constant(
        &self,
        state: &VariablesState,
        dup: &GenInvocation<LabelId<'db>>,
        following: &[StatementWithLocation<'db>],
        signature: &impl Fn(ConcreteLibfuncId) -> &'db LibfuncSignature,
    ) -> bool {
        use cairo_lang_sierra::extensions::const_type::ConstAsImmediateLibfunc;
        use cairo_lang_utils::ordered_hash_set::OrderedHashSet;
        let [input] = dup.args.as_slice() else { return false };
        let Some(VarState::Deferred { info }) = state.variables.get(input) else { return false };
        if info.kind != DeferredOutputKind::Const || self.local_variables.contains_key(input) {
            return false;
        }
        let Some(Statement::Sierra(GenStatement::Invocation(fresh))) =
            self.result.last().map(|s| &s.statement)
        else {
            return false;
        };
        if self.db.lookup_concrete_lib_func(&fresh.libfunc_id).generic_id.0
            != ConstAsImmediateLibfunc::STR_ID
            || fresh.branches[0].results.as_slice() != std::slice::from_ref(input)
        {
            return false;
        }
        let [original, other] = dup.branches[0].results.as_slice() else { return false };
        if original != input || self.local_variables.contains_key(other) {
            return false;
        }
        // Only the retained input may survive a branch. Track at most one
        // temporary copy and require a real store before the first exit.
        let mut copy = Some(other);
        let mut consumed = false;
        let mut exits = OrderedHashSet::<LabelId<'db>>::default();
        for (i, stmt) in following.iter().take(CHECKED_LOOKAHEAD).enumerate() {
            let Statement::Sierra(GenStatement::Invocation(inv)) = &stmt.statement else {
                return false;
            };
            let sig = signature(inv.libfunc_id.clone());
            if !sig.branch_signatures.iter().all(|branch| {
                matches!(
                    branch.ap_change,
                    SierraApChange::Known { .. } | SierraApChange::BranchAlign
                )
            }) {
                return false;
            }
            let kind = self.db.lookup_concrete_lib_func(&inv.libfunc_id);
            if matches!(
                kind.generic_id.0.as_str(),
                FunctionCallLibfunc::STR_ID | CouponCallLibfunc::STR_ID
            ) {
                return false;
            }
            let mut done = false;
            for (arg, param) in inv.args.iter().zip(&sig.param_signatures) {
                if arg == input && kind.generic_id.0 == DupLibfunc::STR_ID {
                    let [retained, next] = inv.branches[0].results.as_slice() else { return false };
                    if copy.is_some()
                        || retained != input
                        || self.local_variables.contains_key(next)
                    {
                        return false;
                    }
                    copy = Some(next);
                } else if arg == input || Some(arg) == copy {
                    if param.allow_const || param.ty != info.ty {
                        return false;
                    }
                    if arg == input {
                        done = true;
                    } else {
                        copy = None;
                        consumed = true;
                    }
                }
            }
            let [GenBranchInfo { target: GenBranchTarget::Fallthrough, .. }, rest @ ..] =
                inv.branches.as_slice()
            else {
                return false;
            };
            if done {
                if copy.is_some() || !consumed || exits.is_empty() {
                    return false;
                }
                return self.check_exits(&following[i + 1..], input, exits);
            }
            for branch in rest {
                let GenBranchTarget::Statement(label) = branch.target else { return false };
                if copy.is_some() || !consumed || !exits.insert(label) {
                    return false;
                }
            }
        }
        false
    }

    fn check_exits(
        &self,
        tail: &[StatementWithLocation<'db>],
        input: &cairo_lang_sierra::ids::VarId,
        mut exits: cairo_lang_utils::ordered_hash_set::OrderedHashSet<LabelId<'db>>,
    ) -> bool {
        for (pos, stmt) in tail.iter().take(EXIT_LOOKAHEAD).enumerate() {
            if let Statement::Label(label) = &stmt.statement
                && exits.swap_remove(&label.id)
            {
                if !self.drops_immediately(&tail[pos + 1..], input) {
                    return false;
                }
                if exits.is_empty() {
                    return true;
                }
            }
        }
        false
    }

    fn drops_immediately(
        &self,
        tail: &[StatementWithLocation<'db>],
        input: &cairo_lang_sierra::ids::VarId,
    ) -> bool {
        use cairo_lang_sierra::extensions::branch_align::BranchAlignLibfunc;
        use cairo_lang_sierra::extensions::drop::DropLibfunc;
        for s in tail.iter().take(LOOKAHEAD) {
            let Statement::Sierra(GenStatement::Invocation(inv)) = &s.statement else {
                return false;
            };
            let kind = self.db.lookup_concrete_lib_func(&inv.libfunc_id);
            match kind.generic_id.0.as_str() {
                BranchAlignLibfunc::STR_ID => (),
                DropLibfunc::STR_ID => {
                    if inv.args.as_slice() == std::slice::from_ref(input) {
                        return true;
                    }
                }
                _ => return false,
            }
        }
        false
    }
}
