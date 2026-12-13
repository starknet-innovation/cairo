//! Represent a certified subtotal by a sparse linear form. Only combine
//! literals or identical immutable operands. Do not use the new grouping
//! to justify removing any check from the original source.
use cairo_lang_semantic::corelib::bounded_int_ty;
use cairo_lang_semantic::{GenericArgumentId, TypeId};
use salsa::Database;

use super::{Movement, Operation, Signed, Target, Term, bounded_function, names, wide};
use crate::ids::FunctionId;
use crate::{Lowered, VarUsage};

enum Value<'db> {
    Source(Term<'db>),
    Apply(FunctionId<'db>, Box<(Plan<'db>, Plan<'db>)>),
}

/// Resolve every Sierra operation before committing to a schedule.
pub(super) struct Plan<'db> {
    value: Value<'db>,
    ty: TypeId<'db>,
    range: Signed,
    cost: usize,
}

impl<'db> Plan<'db> {
    fn term(t: Term<'db>) -> Self {
        Self { ty: t.ty, range: t.range, value: Value::Source(t), cost: 0 }
    }

    fn combine(
        self,
        db: &'db dyn Database,
        op: Operation,
        rhs: Self,
        limit: Signed,
        target: Target,
    ) -> Option<Self> {
        let range = self.range.plan(op, rhs.range, limit, target)?;
        let ty = bounded_int_ty(db, range.lo.into(), range.hi.into());
        let args = [self.ty, rhs.ty].map(GenericArgumentId::Type).to_vec();
        let (helper, name) = names(op);
        let f = bounded_function(db, helper, name, args, &[("Result", ty)])?;
        let cost = self.cost + rhs.cost + 1;
        Some(Self { range, ty, cost, value: Value::Apply(f, Box::new((self, rhs))) })
    }

    pub(super) fn emit(
        self,
        db: &'db dyn Database,
        lowered: &mut Lowered<'db>,
        site: wide::Site<'db>,
    ) -> (TypeId<'db>, VarUsage<'db>) {
        let usage = match self.value {
            Value::Source(t) => t.emit(db, lowered, site),
            Value::Apply(f, pair) => {
                let (lhs, rhs) = *pair;
                let a = lhs.emit(db, lowered, site).1;
                let b = rhs.emit(db, lowered, site).1;
                wide::call(db, lowered, site, f, vec![a, b], self.ty)
            }
        };
        (self.ty, usage)
    }
}

/// All leaves are nonnegative. Visit positive coefficients before
/// negative ones. This can overflow the intermediate type even though
/// the source order fits, so check every node and keep the old plan
/// whenever the alternative cannot be typed.
pub(super) fn cheaper<'db>(
    db: &'db dyn Database,
    xs: &[Movement<'db>],
    limit: Signed,
    original: Signed,
) -> Option<Plan<'db>> {
    let target = Target::get(db);
    if !target.const_as_immediate || xs.len() < 3 {
        return None;
    }
    let mut constants = 0i128;
    let mut terms = Vec::<(Term<'db>, i128)>::new();
    for m in xs {
        let sign = if m.op == xs[0].op { 1 } else { -1 };
        if let Some(v) = m.amount.usage {
            if let Some((_, count)) =
                terms.iter_mut().find(|(t, _)| t.usage.is_some_and(|u| u.var_id == v.var_id))
            {
                // At most WINDOW occurrences in the input.
                *count += sign;
            } else {
                terms.push((m.amount, sign));
            }
        } else {
            constants = constants.checked_add(m.amount.range.lo.checked_mul(sign)?)?;
        }
    }
    terms.retain(|(_, c)| *c != 0);
    if constants != 0 || terms.is_empty() {
        let abs = constants.checked_abs()?;
        if abs > limit.hi {
            return None;
        }
        terms.push((Term::constant(db, abs), if constants < 0 { -1 } else { 1 }));
    }
    let cost = terms.len() - 1 + terms.iter().filter(|(_, n)| n.abs() > 1).count();
    if cost >= xs.len() - 1 {
        return None;
    }
    let mut sum: Option<Plan<'db>> = None;
    for op in [Operation::Add, Operation::Sub] {
        for &(t, n) in &terms {
            if (n > 0) != (op == Operation::Add) {
                continue;
            }
            let mut next = Plan::term(t);
            if n.abs() > 1 {
                let scale = Plan::term(Term::constant(db, n.abs()));
                next = next.combine(db, Operation::Mul, scale, limit, target)?;
            }
            sum = Some(match sum {
                Some(cur) => cur.combine(db, op, next, limit, target)?,
                None if op == Operation::Add => next,
                None => return None,
            });
        }
    }
    let sum = sum?;
    (sum.cost == cost && original.includes(sum.range)).then_some(sum)
}
