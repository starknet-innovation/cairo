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
