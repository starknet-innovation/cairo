//! Factor w*x + offset - w*y into (x-y)*w + offset in the prime field.
//! Use exact core function IDs and a closed, contiguous single-use region.
use cairo_lang_semantic::helper::ModuleHelper;
use salsa::Database;

use crate::analysis::use_sites::UseSites;
use crate::ids::{FunctionId, SemanticFunctionIdEx};
use crate::{Lowered, Statement, VarUsage};

struct Ops<'db> {
    mul: FunctionId<'db>,
    add: FunctionId<'db>,
    sub: FunctionId<'db>,
}

impl<'db> Ops<'db> {
    fn terms(&self, region: &[Statement<'db>]) -> Option<[VarUsage<'db>; 4]> {
        let [
            Statement::Call(lhs),
            Statement::Call(sum),
            Statement::Call(rhs),
            Statement::Call(diff),
        ] = region
        else {
            return None;
        };
        if lhs.function != self.mul
            || sum.function != self.add
            || rhs.function != self.mul
            || diff.function != self.sub
        {
            return None;
        }
        if [lhs, sum, rhs, diff].iter().any(|c| {
            c.with_coupon
                || c.is_specialization_base_call
                || c.inputs.len() != 2
                || c.outputs.len() != 1
        }) {
            return None;
        }
        if sum.inputs[0].var_id != lhs.outputs[0]
            || diff.inputs[0].var_id != sum.outputs[0]
            || diff.inputs[1].var_id != rhs.outputs[0]
            || lhs.inputs[0].var_id != rhs.inputs[0].var_id
        {
            return None;
        }
        Some([lhs.inputs[0], lhs.inputs[1], rhs.inputs[1], sum.inputs[1]])
    }
}

pub(super) fn fold<'db>(db: &'db dyn Database, lowered: &mut Lowered<'db>) {
    let target = super::OptimizationTarget::get(db);
    if !target.field_sum
        || !target.field_product
        || !target.field_debit
        || !lowered.blocks.iter().any(|(_, b)| b.statements.len() >= 4)
    {
        return;
    }
    let core = ModuleHelper::core(db);
    let ops = Ops {
        mul: core.function_id("felt252_mul", vec![]).lowered(db),
        add: core.function_id("felt252_add", vec![]).lowered(db),
        sub: core.function_id("felt252_sub", vec![]).lowered(db),
    };
    if !lowered.blocks.iter().any(|(_, b)| b.statements.windows(4).any(|w| ops.terms(w).is_some()))
    {
        return;
    }
    let uses = UseSites::analyze(lowered);
    for block in lowered.blocks.iter_mut() {
        let stmts = &mut block.statements;
        let mut i = 0;
        let mut skip = Vec::new();
        while i + 4 <= stmts.len() {
            let region = &mut stmts[i..i + 4];
            let Some([w, x, y, offset]) = ops.terms(region) else {
                i += 1;
                continue;
            };
            if region[..3].iter().any(|s| uses.use_count(s.outputs()[0]) != 1) {
                i += 1;
                continue;
            }
            let [Statement::Call(first), Statement::Call(second), _, Statement::Call(last)] =
                region
            else {
                unreachable!()
            };
            first.function = ops.sub;
            first.inputs = vec![x, y];
            second.function = ops.mul;
            second.inputs[1] = w;
            last.function = ops.add;
            last.inputs[1] = offset;
            skip.push(i + 2);
            i += 4;
        }
        if !skip.is_empty() {
            let mut remove = skip.into_iter().peekable();
            let mut index = 0;
            stmts.retain(|_| {
                let keep = remove.next_if_eq(&index).is_none();
                index += 1;
                keep
            });
        }
    }
}
