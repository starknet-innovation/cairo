//! Partition an ordered sequence of nonnegative credits and debits.
//! Each edge of the search graph keeps exactly its final check. An
//! unchanged one-instruction edge is always available.
use super::{Operation, Signed, Target};

#[derive(Clone, Copy)]
pub(crate) struct Update {
    pub op: Operation,
    pub amount: Signed,
}

/// Restrict the quadratic search to short stretches of consecutive
/// checked updates. Long stretches are partitioned into separate windows.
pub(crate) const WINDOW: usize = 32;

/// Normalize toward the first movement. Track the sum of the *lower*
/// bound of each delta, not the lower bound of a difference of cumulative
/// intervals. Every suffix is nonnegative if and only if this sum is at
/// least its previous maximum. The matching endpoint is the only check
/// required when both prefix and suffix certificates hold.
pub(crate) fn schedule(xs: &[Update], max: i128, target: Target) -> Option<Vec<(usize, usize)>> {
    if !(3..=WINDOW).contains(&xs.len())
        || !target.bounded_add
        || !target.bounded_sub
        || !target.upcast
        || target.max_materializations > 2
        || xs.iter().any(|x| {
            x.op == Operation::Mul
                || x.amount.lo < 0
                || x.amount.lo > x.amount.hi
                || x.amount.hi > max
        })
    {
        return None;
    }
    // Keep the earlier scheduler unless we beat even one check per run.
    let runs = 1 + xs.windows(2).filter(|w| w[0].op != w[1].op).count();
    if runs < 3 {
        return None;
    }
    let mut best = [(usize::MAX, 0); WINDOW + 1];
    best[0] = (0, 0);
    for i in 0..xs.len() {
        let mut low = 0_i128;
        let mut high = 0_i128;
        let mut peak = 0_i128;
        for (j, x) in xs.iter().enumerate().skip(i) {
            let same = x.op == xs[i].op;
            let Signed { lo, hi } = x.amount;
            let Some(a) = low.checked_add(if same { lo } else { -hi }) else { break };
            let Some(b) = high.checked_add(if same { hi } else { -lo }) else { break };
            if a < 0 || b > max {
                break;
            }
            (low, high) = (a, b);
            if same && low >= peak && best[i].0 + 1 < best[j + 1].0 {
                best[j + 1] = (best[i].0 + 1, i);
            }
            peak = peak.max(low);
        }
    }
    let mut end = xs.len();
    if best[end].0 >= runs {
        return None;
    }
    let mut chosen = Vec::with_capacity(best[end].0);
    while end > 0 {
        let start = best[end].1;
        if start + 1 < end {
            chosen.push((start, end));
        }
        end = start;
    }
    Some(chosen)
}

#[cfg(test)]
mod tests {
    use super::Operation::{Add, Sub};
    use super::*;

    #[test]
    fn both_ends_and_each_typed_prefix_must_fit() {
        let point = |n| Update { op: Add, amount: Signed { lo: n, hi: n } };
        let correction = Update { op: Sub, amount: Signed { lo: 0, hi: 255 } };
        let input = [point(255), correction, point(255)];
        let t = Target::SIERRA;
        assert_eq!(schedule(&input, 510, t), Some(vec![(0, 3)]));
        for x in [[point(254), correction, point(256)], [point(256), correction, point(254)]] {
            assert_eq!(schedule(&x, 510, t), None);
        }
        assert_eq!(schedule(&input, 509, t), None);
        for target in [
            Target { bounded_sub: false, ..t },
            Target { bounded_add: false, ..t },
            Target { upcast: false, ..t },
            Target { max_materializations: 3, ..t },
        ] {
            assert_eq!(schedule(&input, 510, target), None);
        }
        assert_eq!(schedule(&[point(i128::MAX), correction, point(i128::MAX)], i128::MAX, t), None);
    }

    #[test]
    fn retain_distinct_extrema() {
        let up = Update { op: Add, amount: Signed { lo: 7, hi: 7 } };
        let down = Update { op: Sub, ..up };
        let xs = [up, down, up, down, up, down];
        assert_eq!(schedule(&xs, 7, Target::SIERRA), Some(vec![(1, 6)]));
    }

    /// Independent enumeration of every partition of every six-step
    /// program over the indicated widths. Recompute both ends directly.
    #[test]
    fn shortest_valid_partition() {
        fn legal(xs: &[Update]) -> bool {
            let direction = xs[0].op;
            let sum = |part: &[Update], high: bool| {
                part.iter()
                    .map(|x| {
                        let forward = x.op == direction;
                        let value = if high == forward { x.amount.hi } else { x.amount.lo };
                        if forward { value } else { -value }
                    })
                    .sum::<i128>()
            };
            xs.last().unwrap().op == direction
                && (0..=xs.len()).all(|i| {
                    let (a, b) = xs.split_at(i);
                    sum(a, false) >= 0 && sum(b, false) >= 0 && sum(a, true) <= 7
                })
        }
        let intervals = [Signed { lo: 0, hi: 1 }, Signed { lo: 1, hi: 1 }, Signed { lo: 2, hi: 3 }];
        for mut code in 0..6usize.pow(6) {
            let xs: [Update; 6] = std::array::from_fn(|_| {
                let digit = code % 6;
                code /= 6;
                Update { op: if digit < 3 { Add } else { Sub }, amount: intervals[digit % 3] }
            });
            let mut optimum = xs.len();
            for cuts in 0..32u32 {
                let mut start = 0;
                if (0..6).all(|i| {
                    if i != 5 && cuts & (1 << i) == 0 {
                        return true;
                    }
                    let valid = legal(&xs[start..=i]);
                    start = i + 1;
                    valid
                }) {
                    optimum = optimum.min(1 + cuts.count_ones() as usize);
                }
            }
            let runs = 1 + xs.windows(2).filter(|w| w[0].op != w[1].op).count();
            match schedule(&xs, 7, Target::SIERRA) {
                None => assert!(optimum >= runs),
                Some(plan) => {
                    let mut boundary = xs.len();
                    let mut cost = xs.len();
                    for (start, end) in plan {
                        assert!(start + 1 < end && end <= boundary && legal(&xs[start..end]));
                        boundary = start;
                        cost -= end - start - 1;
                    }
                    assert_eq!(cost, optimum);
                    assert!(cost < runs);
                }
            }
        }
    }
}
