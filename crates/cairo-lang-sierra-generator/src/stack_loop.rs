//! Peel the first iteration of a metered reduction, then jump on the stack.
//!
//! At function entry the parameters are FP-relative. A recursive call would
//! read them from the top of the stack instead. Execute the original first
//! iteration unchanged to establish the stack layout without copying arguments
//! on entry. Every subsequent tail site supplies that same layout. A clone
//! needs fresh labels, but all variables are consumed before the renames.
mod reduction;

use cairo_lang_lowering::ids::{
    ConcreteFunctionWithBodyId, ConcreteFunctionWithBodyLongId, GeneratedFunction,
    GeneratedFunctionKey,
};
use cairo_lang_sierra::extensions::lib_func::SierraApChange;
use cairo_lang_sierra::program::{GenBranchTarget, GenStatement};
use cairo_lang_utils::Intern;
use salsa::Database;

use crate::db::{SierraGenGroup, stack_loop_policy};
use crate::pre_sierra::{Function, Label, LabelId, LabelLongId, Statement, StatementWithLocation};
use crate::program_generator::{try_get_function_with_body_id, with_dummy_callees};
use crate::utils::{
    disable_ap_tracking_libfunc_id, get_libfunc_signature, jump_libfunc_id, jump_statement,
    rename_libfunc_id, simple_basic_statement,
};

pub(crate) fn candidate<'db>(
    db: &'db dyn Database,
    id: ConcreteFunctionWithBodyId<'db>,
    original: &Function<'db>,
) -> Option<Function<'db>> {
    if !matches!(
        id.long(db),
        ConcreteFunctionWithBodyLongId::Generated(GeneratedFunction {
            key: GeneratedFunctionKey::Loop(_),
            ..
        })
    ) {
        return None;
    }
    let (budget, check) = stack_loop_policy(db)?;
    let plan = plan(db, id, original)?;
    // Omit the entry label, disable, call and return. The two renamed
    // argument lists replace the calls, with one extra unconditional jump.
    let body_len =
        original.body.iter().filter(|s| matches!(s.statement, Statement::Sierra(_))).count();
    let growth = body_len.checked_add(2 * original.parameters.len())?.checked_sub(4)?;
    if growth > budget {
        return None;
    }
    let replacement = peel(db, id, original, plan, budget)?;
    check(with_dummy_callees(db, id, &replacement).ok()?).then_some(replacement)
}

struct Plan {
    index: usize,
    max_label: usize,
}

fn plan<'db>(
    db: &'db dyn Database,
    id: ConcreteFunctionWithBodyId<'db>,
    f: &Function<'db>,
) -> Option<Plan> {
    use GenStatement::{Invocation, Return};
    use Statement::Sierra;
    // In particular, reject a locals prologue. The second iteration shares
    // the first frame, so it cannot reinitialize local cells.
    let [entry, disable, gas, ..] = f.body.as_slice() else { return None };
    let Statement::Label(label) = &entry.statement else { return None };
    let Sierra(Invocation(first)) = &disable.statement else { return None };
    let Sierra(Invocation(guard)) = &gas.statement else { return None };
    if label.id != f.entry_point
        || first.libfunc_id != disable_ap_tracking_libfunc_id(db)
        || db.lookup_concrete_lib_func(&guard.libfunc_id).generic_id != "withdraw_gas".into()
    {
        return None;
    }
    let mut arithmetic = false;
    let mut site = None;
    let mut max_label = 0;
    for (i, stmt) in f.body.iter().enumerate() {
        if let Statement::Label(l) = &stmt.statement {
            max_label = max_label.max(l.id.long(db).id);
        }
        let Sierra(Invocation(inv)) = &stmt.statement else { continue };
        let kind = db.lookup_concrete_lib_func(&inv.libfunc_id);
        let callee = try_get_function_with_body_id(db, stmt);
        if callee == Some(id) {
            let Sierra(Return(ret)) = &f.body.get(i + 1)?.statement else { return None };
            let [branch] = inv.branches.as_slice() else { return None };
            // A sequential transfer is a parallel assignment only when no
            // destination clobbers another source. Require disjoint lists.
            if site.is_some()
                || kind.generic_id != "function_call".into()
                || branch.target != GenBranchTarget::Fallthrough
                || *ret != branch.results
                || inv.args.len() != f.parameters.len()
                || inv.args.iter().any(|a| f.parameters.iter().any(|p| *a == p.id))
            {
                return None;
            }
            site = Some(i);
            continue;
        }
        // No interior merges or unknown AP changes. Both can invalidate
        // references that were previously stable because they used FP.
        match kind.generic_id.0.as_str() {
            "jump" | "enable_ap_tracking" | "revoke_ap_tracking" | "get_available_gas"
            | "get_unspent_gas" => return None,
            "u8_overflowing_add"
            | "u16_overflowing_add"
            | "u32_overflowing_add"
            | "u64_overflowing_add"
            | "u128_overflowing_add"
            | "i8_overflowing_add"
            | "i16_overflowing_add"
            | "i32_overflowing_add"
            | "i64_overflowing_add"
            | "i128_overflowing_add" => arithmetic = true,
            _ => (),
        }
        if let Some(target) = callee
            && !matches!(db.get_ap_change(target).ok()?, SierraApChange::Known { .. })
        {
            return None;
        }
        if i > 1
            && get_libfunc_signature(db, &inv.libfunc_id)
                .branch_signatures
                .iter()
                .any(|b| matches!(b.ap_change, SierraApChange::Unknown))
        {
            return None;
        }
    }
    if !arithmetic {
        return None;
    }
    Some(Plan { index: site?, max_label })
}

fn peel<'db>(
    db: &'db dyn Database,
    id: ConcreteFunctionWithBodyId<'db>,
    original: &Function<'db>,
    Plan { index, max_label }: Plan,
    budget: usize,
) -> Option<Function<'db>> {
    let mut f = original.clone();
    let Statement::Sierra(GenStatement::Invocation(call)) = &f.body[index].statement else {
        return None;
    };
    let header = LabelLongId { parent: id, id: max_label.checked_add(1)? }.intern(db);
    let mut tail = Vec::new();
    for (arg, p) in call.args.iter().zip(&f.parameters) {
        let rename = simple_basic_statement(
            rename_libfunc_id(db, p.ty.clone()),
            std::slice::from_ref(arg),
            std::slice::from_ref(&p.id),
        );
        tail.push(StatementWithLocation { statement: rename, location: f.body[index].location });
    }
    let offset = max_label.checked_add(2)?;
    let relabel = |l: &mut LabelId<'db>| -> Option<()> {
        if l.long(db).parent != id || *l == f.entry_point {
            return None;
        }
        *l = LabelLongId { parent: id, id: l.long(db).id.checked_add(offset)? }.intern(db);
        Some(())
    };
    let mut copy = f.body[2..].to_vec();
    for stmt in &mut copy {
        match &mut stmt.statement {
            Statement::Label(label) => relabel(&mut label.id)?,
            Statement::Sierra(GenStatement::Invocation(inv)) => {
                for branch in &mut inv.branches {
                    if let GenBranchTarget::Statement(label) = &mut branch.target {
                        relabel(label)?;
                    }
                }
            }
            _ => (),
        }
    }
    if let Some(reduced) = reduction::promote(db, original, index, header, &tail, &copy, budget) {
        return Some(reduced);
    }
    let mut back = tail.clone();
    back.push(StatementWithLocation {
        statement: jump_statement(jump_libfunc_id(db), header),
        location: f.body[index].location,
    });
    copy.splice(index - 2..index, back);
    tail.push(Statement::Label(Label { id: header }).into_statement_without_location());
    tail.extend(copy);
    f.body.splice(index..index + 2, tail);
    Some(f)
}
