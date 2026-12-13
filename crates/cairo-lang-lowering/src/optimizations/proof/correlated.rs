//! Certify a series of debits and credits from the same immutable inputs.
//! A different SSA id with the same bounds is an independent quantity.
use super::schedule::{Update, WINDOW};
use super::{Operation, Signed, Target};

/// `key` identifies the *narrow* SSA operand of a widening operation.
/// Literals have no key and a singleton range.
#[derive(Clone, Copy)]
pub(crate) struct Change {
    pub update: Update,
    pub key: Option<usize>,
}

/// Replace the contribution of one coefficient. Only its sign before
/// this unit change determines which endpoint to use. The new lower
/// bound can go up even for a term whose declared minimum is zero.
fn extend(
    balance: &mut Signed,
    counts: &mut [i32; WINDOW],
    slot: usize,
    step: Signed,
    forward: bool,
) -> Option<()> {
    let c = counts[slot];
    let (min, max) = if (forward && c >= 0) || (!forward && c > 0) {
        (step.lo, step.hi)
    } else {
        (step.hi, step.lo)
    };
    if forward {
        balance.lo = balance.lo.checked_add(min)?;
        balance.hi = balance.hi.checked_add(max)?;
        counts[slot] += 1;
    } else {
        balance.lo = balance.lo.checked_sub(min)?;
        balance.hi = balance.hi.checked_sub(max)?;
        counts[slot] -= 1;
    }
    Some(())
}

/// Consider the complete window when the interval scheduler would retain
/// multiple checks. Recompute *both* ends from zero. Subtracting two
/// bounds on prefixes does not bound a suffix when operands repeat.
pub(crate) fn certify(xs: &[Change], max: i128, target: Target) -> Option<Signed> {
    if !(3..=WINDOW).contains(&xs.len())
        || !target.const_as_immediate
        || !target.upcast
        || !target.bounded_add
        || !target.bounded_sub
        || target.max_materializations > 2
    {
        return None;
    }
    let direction = xs[0].update.op;
    let limit = Signed { lo: 0, hi: max };
    if xs.last()?.update.op != direction {
        return None;
    }
    let mut slots = [0; WINDOW];
    let mut paired = false;
    for (i, x) in xs.iter().enumerate() {
        if x.update.op == Operation::Mul || !limit.includes(x.update.amount) {
            return None;
        }
        slots[i] = i;
        if x.key.is_none() {
            if x.update.amount.lo != x.update.amount.hi {
                return None;
            }
            continue;
        }
        if let Some(j) = xs[..i].iter().position(|y| y.key == x.key) {
            if xs[j].update.amount != x.update.amount {
                return None;
            }
            paired |= xs[j].update.op != x.update.op;
            slots[i] = j;
        }
    }
    if !paired {
        return None;
    }
    let scan = |reverse: bool| {
        let mut counts = [0; WINDOW];
        let mut sum = Signed { lo: 0, hi: 0 };
        for j in 0..xs.len() {
            let i = if reverse { xs.len() - 1 - j } else { j };
            let x = xs[i].update;
            extend(&mut sum, &mut counts, slots[i], x.amount, x.op == direction)?;
            if !limit.includes(sum) {
                return None;
            }
        }
        Some(sum)
    };
    let sum = scan(false)?;
    (scan(true)? == sum).then_some(sum)
}

#[cfg(test)]
mod tests {
    use super::Operation::{Add, Sub};
    use super::*;

    fn change(op: Operation, key: usize) -> Change {
        Change { key: Some(key), update: Update { op, amount: Signed { lo: 1, hi: 3 } } }
    }

    #[test]
    fn inputs_are_identified_by_source_and_checked_for_consistency() {
        let a = change(Add, 42);
        let b = change(Sub, 42);
        let t = Target::SIERRA;
        assert_eq!(certify(&[a, b, a], 3, t), Some(a.update.amount));
        assert_eq!(certify(&[b, a, b], 3, t), Some(b.update.amount));
        assert_eq!(certify(&[a, change(Sub, 41), a], 3, t), None);
        let mut inconsistent = b;
        inconsistent.update.amount.hi = 2;
        assert_eq!(certify(&[a, inconsistent, a], 3, t), None);
        assert_eq!(certify(&[a, b, a], 2, t), None);
        assert_eq!(certify(&[a, b, a], 3, Target { upcast: false, ..t }), None);
        assert_eq!(certify(&[a, b, a], 3, Target { const_as_immediate: false, ..t }), None);
        let mut huge = a;
        huge.update.amount.hi = i128::MAX;
        let mut undo = huge;
        undo.update.op = Sub;
        assert_eq!(certify(&[huge, huge, undo, huge], i128::MAX, t), None);
    }

    #[test]
    fn exhaustive_prefix_and_suffix_bounds() {
        // 4^7 programs, each evaluated at every point in a two-variable box.
        let alphabet = [change(Add, 1), change(Sub, 1), change(Add, 2), change(Sub, 2)];
        for bits in 0..4_usize.pow(7) {
            let xs: [Change; 7] = std::array::from_fn(|i| alphabet[(bits >> (2 * i)) & 3]);
            let dir = xs[0].update.op;
            let mut ok = xs[6].update.op == dir
                && xs
                    .iter()
                    .any(|x| xs.iter().any(|y| x.key == y.key && x.update.op != y.update.op));
            let mut lo = i128::MAX;
            let mut hi = i128::MIN;
            for a in 1..=3_i128 {
                for b in 1..=3_i128 {
                    let deltas = xs.map(|x| {
                        let n = if x.key == Some(1) { a } else { b };
                        if x.update.op == dir { n } else { -n }
                    });
                    let total: i128 = deltas.iter().sum();
                    lo = lo.min(total);
                    hi = hi.max(total);
                    let mut s = 0;
                    for d in deltas {
                        s += d;
                        ok &= s >= 0 && s <= total && total <= 12;
                    }
                }
            }
            assert_eq!(certify(&xs, 12, Target::SIERRA), ok.then_some(Signed { lo, hi }), "{bits}");
        }
    }
}
