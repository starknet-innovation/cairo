//! Propose a second representation for the final SSA graph. Consumers
//! must cost the complete generated function before accepting the proposal.
use cairo_lang_semantic::GenericArgumentId;
use cairo_lang_semantic::corelib::{CorelibSemantic, bounded_int_ty};
use cairo_lang_semantic::items::constant::ConstValue;
use cairo_lang_semantic::items::functions::GenericFunctionId;
use cairo_lang_utils::Intern;
use cairo_lang_utils::unordered_hash_map::UnorderedHashMap;
use salsa::Database;

use super::{ConstFoldingContext, Interval, Operation, Target, bounded_function, names};
use crate::analysis::use_sites::UseSites;
use crate::db::LoweringGroup;
use crate::ids::{ConcreteFunctionWithBodyId, SemanticFunctionIdEx};
use crate::optimizations::proof::valid;
use crate::optimizations::validate::validate;
use crate::{Lowered, Statement, StatementCall, StatementConst, VarUsage, Variable, VariableId};

fn singleton(n: u128) -> Interval {
    Interval { lo: n, hi: n }
}

#[derive(Debug, Clone, Copy, Eq, PartialEq)]
struct Form {
    /// A scale before the final translation, with its checked result.
    prefix: Option<(u128, Interval)>,
    op: Operation,
    k: u128,
}

/// All links are increasing affine maps on a non-singleton interval. Its
/// endpoints determine the line uniquely. Reconstruct both endpoints of
/// each proposed Sierra operation, including the intermediate product.
fn synthesize(from: Interval, to: Interval, target: Target) -> Option<Form> {
    if from.lo >= from.hi || to.lo >= to.hi || !target.upcast {
        return None;
    }
    let m = (to.hi - to.lo) / (from.hi - from.lo);
    let mut scaled = from;
    let prefix = if m == 1 {
        None
    } else {
        scaled = Interval { lo: from.lo.checked_mul(m)?, hi: from.hi.checked_mul(m)? };
        if m == 0
            || !target.bounded_mul
            || !valid(Operation::Mul, from, singleton(m), scaled, u128::MAX)
        {
            return None;
        }
        if scaled == to {
            return Some(Form { prefix: None, op: Operation::Mul, k: m });
        }
        Some((m, scaled))
    };
    let (op, k) = if scaled.lo > to.lo {
        (Operation::Sub, scaled.lo - to.lo)
    } else {
        (Operation::Add, to.lo - scaled.lo)
    };
    let supported =
        if op == Operation::Sub { target.bounded_sub } else { k == 0 || target.bounded_add };
    (supported && valid(op, scaled, singleton(k), to, u128::MAX)).then_some(Form { prefix, op, k })
}

struct Rewrite<'db> {
    source: VarUsage<'db>,
    form: Form,
}

impl<'db> Rewrite<'db> {
    fn emit(
        self,
        ctx: &mut ConstFoldingContext<'db, '_>,
        mut call: StatementCall<'db>,
        statements: &mut Vec<Statement<'db>>,
    ) -> Option<()> {
        let db = ctx.db;
        let Form { prefix, op, k } = self.form;
        let mut source = self.source;
        if let Some((m, range)) = prefix {
            let ty = bounded_int_ty(db, range.lo.into(), range.hi.into());
            let var_id = ctx.variables.alloc(Variable::with_default_context(db, ty, call.location));
            let mut scale = call.clone();
            scale.outputs = vec![var_id];
            let form = Form { prefix: None, op: Operation::Mul, k: m };
            Self { source, form }.emit(ctx, scale, statements)?;
            source = VarUsage { var_id, location: call.location };
        }
        let src = ctx.variables[source.var_id].ty;
        let dest = ctx.variables[call.outputs[0]].ty;
        if k == 0 {
            let args = [src, dest].map(GenericArgumentId::Type).to_vec();
            call.function = db.core_info().upcast_fn.concretize(db, args).lowered(db);
            call.inputs = vec![source];
        } else {
            let ty = bounded_int_ty(db, k.into(), k.into());
            let (helper, name) = names(op);
            let args = [src, ty].map(GenericArgumentId::Type).to_vec();
            call.function = bounded_function(db, helper, name, args, &[("Result", dest)])?;
            let value = ConstValue::Int(k.into(), ty).intern(db);
            let var_id = ctx.variables.alloc(Variable::with_default_context(db, ty, call.location));
            statements.push(Statement::Const(StatementConst::new_flat(value, var_id)));
            call.inputs = vec![source, VarUsage { var_id, location: call.location }];
        }
        statements.push(Statement::Call(call));
        Some(())
    }
}

fn operation<'db>(db: &'db dyn Database, call: &StatementCall<'db>) -> Option<Operation> {
    if call.with_coupon
        || call.is_specialization_base_call
        || call.inputs.len() != 2
        || call.outputs.len() != 1
    {
        return None;
    }
    let (id, _) = call.function.get_extern(db)?;
    let lib = super::super::priv_const_folding_info(db);
    if id == lib.bounded_int_add {
        Some(Operation::Add)
    } else if id == lib.bounded_int_sub {
        Some(Operation::Sub)
    } else if id == lib.bounded_int_mul {
        Some(Operation::Mul)
    } else {
        None
    }
}

/// Create an alternative for the compiler's closed-function cost comparison.
/// A checked match, a cast to a less precise interval, and a join all break
/// the chain. No constant can be propagated across a failing source check.
pub fn affine_candidate<'db>(
    db: &'db dyn Database,
    function: ConcreteFunctionWithBodyId<'db>,
    original: &Lowered<'db>,
) -> Option<Lowered<'db>> {
    if db.optimizations().skip_const_folding()
        || !original.blocks.iter().any(|(_, block)| {
            block
                .statements
                .iter()
                .filter(|s| matches!(s,Statement::Call(c) if operation(db,c).is_some()))
                .nth(1)
                .is_some()
        })
    {
        return None;
    }
    let target = Target::get(db);
    let mut lowered = original.clone();
    let mut ctx = ConstFoldingContext::new(db, function, &mut lowered.variables);
    let mut removable = vec![false; ctx.variables.len()];
    let mut plans = UnorderedHashMap::<VariableId, Rewrite<'db>>::default();
    let mut origins = UnorderedHashMap::<VariableId, (VarUsage<'db>, usize)>::default();
    for (_, block) in original.blocks.iter() {
        origins.clear();
        for stmt in &block.statements {
            let Statement::Call(c) = stmt else { continue };
            let Some(op) = operation(db, c) else { continue };
            let lhs = c.inputs[0];
            let rhs = c.inputs[1].var_id;
            let out = c.outputs[0];
            let range = |id: VariableId| ctx.unsigned_interval(ctx.variables[id].ty);
            let (Some(a), Some(b), Some(result)) = (range(lhs.var_id), range(rhs), range(out))
            else {
                continue;
            };
            if b.lo != b.hi
                || a.lo >= a.hi
                || result.lo >= result.hi
                || !valid(op, a, b, result, u128::MAX)
            {
                continue;
            }
            removable[rhs.index()] = true;
            removable[out.index()] = true;
            let (source, depth) = origins.get(&lhs.var_id).copied().unwrap_or((lhs, 0));
            origins.insert(out, (source, depth + 1));
            if depth > 0
                && let Some(form) = synthesize(range(source.var_id)?, result, target)
                && (form.prefix.is_none() || depth > 1)
            {
                plans.insert(out, Rewrite { source, form });
            }
        }
    }
    if plans.is_empty() {
        return None;
    }
    for block in lowered.blocks.iter_mut() {
        let old = std::mem::take(&mut block.statements);
        for stmt in old {
            if let Statement::Call(c) = &stmt
                && c.outputs.len() == 1
                && let Some(plan) = plans.remove(&c.outputs[0])
            {
                plan.emit(&mut ctx, c.clone(), &mut block.statements)?;
            } else {
                block.statements.push(stmt);
            }
        }
    }
    // Recompute multiplicities including return, goto and match uses. A shared
    // result stays live even when one of its consumers is rewritten.
    removable.resize(lowered.variables.len(), true);
    let sites = UseSites::analyze(&lowered);
    let mut counts: Vec<_> = lowered.variables.iter().map(|(id, _)| sites.use_count(id)).collect();
    for block in lowered.blocks.iter_mut().rev() {
        block.statements.reverse();
        block.statements.retain(|s| {
            let delete = match s {
                Statement::Const(c) => {
                    !c.boxed && removable[c.output.index()] && counts[c.output.index()] == 0
                }
                Statement::Call(c)
                    if !c.with_coupon
                        && !c.is_specialization_base_call
                        && c.outputs.len() == 1
                        && counts[c.outputs[0].index()] == 0 =>
                {
                    (removable[c.outputs[0].index()] && operation(db, c).is_some())
                        || (c.inputs.len() == 1
                            && removable[c.inputs[0].var_id.index()]
                            && c.function.get_extern(db).is_some_and(|(id, _)| {
                                GenericFunctionId::Extern(id) == db.core_info().upcast_fn
                            }))
                }
                _ => false,
            };
            if delete {
                for arg in s.inputs() {
                    counts[arg.var_id.index()] -= 1;
                }
            }
            !delete
        });
        block.statements.reverse();
    }
    validate(&lowered).ok()?;
    Some(lowered)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reject_unsupported_and_inexact_forms() {
        let from = Interval { lo: 10, hi: 20 };
        let to = Interval { lo: 30, hi: 70 };
        let full = Target::SIERRA;
        let form = synthesize(from, to, full).unwrap();
        assert_eq!(form.prefix, Some((4, Interval { lo: 40, hi: 80 })));
        assert_eq!((form.op, form.k), (Operation::Sub, 10));
        assert!(synthesize(from, to, Target { bounded_sub: false, ..full }).is_none());
        assert!(synthesize(from, to, Target { bounded_mul: false, ..full }).is_none());
        assert!(synthesize(from, to, Target { upcast: false, ..full }).is_none());
        assert!(synthesize(from, Interval { lo: 30, hi: 71 }, full).is_none());
        assert!(synthesize(singleton(8), to, full).is_none());
        assert!(synthesize(from, singleton(9), full).is_none());
        let top = Interval { lo: u128::MAX - 10, hi: u128::MAX };
        assert!(synthesize(top, to, full).is_none());
        assert_eq!(synthesize(top, top, full).unwrap().k, 0);
    }
}
