use super::Target;

/// Inclusive interval. Only types that can be represented precisely are admitted.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Interval {
    pub lo: u128,
    pub hi: u128,
}

impl Interval {
    /// Split at the first value on the high arm. Check the closed intervals
    /// against the incoming witness, which can itself have a nonzero lower bound.
    pub(crate) fn partition(self, boundary: u128) -> Option<[Self; 2]> {
        let low = Self { lo: self.lo, hi: boundary.checked_sub(1)? };
        let high = Self { lo: boundary, hi: self.hi };
        (low.lo <= low.hi && high.lo <= high.hi && low.hi.checked_add(1) == Some(high.lo))
            .then_some([low, high])
    }

    /// Compute the smallest closed interval containing every edge and
    /// independently check inclusion before using it as a Sierra signature.
    pub(crate) fn hull(mut values: impl Iterator<Item = Self> + Clone) -> Option<Self> {
        let result =
            values.clone().reduce(|a, b| Self { lo: a.lo.min(b.lo), hi: a.hi.max(b.hi) })?;
        values.all(|v| v.lo <= v.hi && result.lo <= v.lo && v.hi <= result.hi).then_some(result)
    }

    /// Require a strict refinement of an existing unsigned representation.
    pub(crate) fn merge(values: impl Iterator<Item = Self> + Clone, wide: Self) -> Option<Self> {
        let result = Self::hull(values)?;
        (result != wide && wide.lo <= result.lo && result.hi <= wide.hi).then_some(result)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Operation {
    Add,
    Sub,
    Mul,
}

fn exact_product(x: u128, y: u128, value: u128) -> bool {
    match value.checked_div(x) {
        None => value == 0,
        Some(q) => q == y && value.is_multiple_of(x),
    }
}

/// Recheck the exact Sierra result signature independently of candidate generation.
/// Subtraction is checked by reconstructing the endpoints with addition. Never
/// validate on saturating or wrapping endpoints.
pub(crate) fn valid(op: Operation, a: Interval, b: Interval, out: Interval, limit: u128) -> bool {
    if a.lo > a.hi
        || b.lo > b.hi
        || a.hi > limit
        || b.hi > limit
        || out.lo > out.hi
        || out.hi > limit
    {
        return false;
    }
    match op {
        Operation::Add => {
            out.lo.checked_sub(a.lo) == Some(b.lo) && out.hi.checked_sub(a.hi) == Some(b.hi)
        }
        Operation::Mul => exact_product(a.lo, b.lo, out.lo) && exact_product(a.hi, b.hi, out.hi),
        Operation::Sub => {
            out.lo.checked_add(b.hi) == Some(a.lo) && out.hi.checked_add(b.lo) == Some(a.hi)
        }
    }
}

pub(crate) fn select(
    target: Target,
    op: Operation,
    a: Interval,
    b: Interval,
    limit: u128,
) -> Option<Interval> {
    let result = match op {
        Operation::Add => Interval { lo: a.lo.checked_add(b.lo)?, hi: a.hi.checked_add(b.hi)? },
        Operation::Mul => Interval { lo: a.lo.checked_mul(b.lo)?, hi: a.hi.checked_mul(b.hi)? },
        Operation::Sub => Interval { lo: a.lo.checked_sub(b.hi)?, hi: a.hi.checked_sub(b.lo)? },
    };
    (valid(op, a, b, result, limit) && target.prefers_bounded(op, limit)).then_some(result)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reject_invalid_certificates_and_unavailable_operations() {
        let a = Interval { lo: 8, hi: 10 };
        let b = Interval { lo: 0, hi: 8 };
        let sub = Interval { lo: 0, hi: 10 };
        assert!(valid(Operation::Sub, a, b, sub, 10));
        assert!(!valid(Operation::Sub, a, b, Interval { lo: 1, ..sub }, 10));
        assert!(!valid(Operation::Sub, b, a, sub, 10));
        assert!(!valid(Operation::Add, a, b, Interval { lo: 8, hi: 17 }, 18));
        assert!(!valid(Operation::Add, a, b, Interval { lo: 8, hi: 18 }, 17));
        let unavailable = Target { bounded_sub: false, ..Target::SIERRA };
        assert_eq!(select(unavailable, Operation::Sub, a, b, 10), None);
        let expensive = Target { max_materializations: 3, ..Target::SIERRA };
        assert_eq!(select(expensive, Operation::Sub, a, b, 10), None);
        assert!(!valid(Operation::Mul, a, b, Interval { lo: 0, hi: 81 }, 100));
        let full = Interval { lo: 0, hi: u128::MAX };
        assert_eq!(select(Target::SIERRA, Operation::Mul, full, b, u128::MAX), None);
        assert_eq!(select(Target::SIERRA, Operation::Add, full, b, u128::MAX), None);
        assert_eq!(select(Target::SIERRA, Operation::Sub, full, b, u128::MAX), None);
    }

    #[test]
    fn merge_checks_every_edge_and_keeps_nonzero_lower_bounds() {
        let wide = Interval { lo: 0, hi: u128::MAX };
        let a = Interval { lo: 19, hi: 255 };
        let b = Interval { lo: 512, hi: 512 };
        let bad = Interval { lo: 3, hi: 2 };
        let merged = Interval { lo: 19, hi: 512 };
        assert_eq!(Interval::hull([wide, a].into_iter()), Some(wide));
        assert_eq!(Interval::hull([wide, bad].into_iter()), None);
        assert_eq!(Interval::hull([].into_iter()), None);
        assert_eq!(Interval::merge([a, b, a].into_iter(), wide), Some(merged));
        assert_eq!(Interval::merge([b, a].into_iter(), wide), Some(merged));
        assert_eq!(Interval::merge([a, wide, b].into_iter(), wide), None);
        assert_eq!(Interval::merge([a, bad, b].into_iter(), wide), None);
        assert_eq!(Interval::merge([b, a].into_iter(), a), None);
        assert_eq!(Interval::merge([].into_iter(), wide), None);
    }

    #[test]
    fn split_exactly_partitions_each_input() {
        for hi in 0..=15 {
            for lo in 0..=hi {
                let source = Interval { lo, hi };
                for b in 0..=16 {
                    let parts = source.partition(b);
                    assert_eq!(parts.is_some(), lo < b && b <= hi);
                    if let Some([low, high]) = parts {
                        for x in 0..=16 {
                            assert_eq!((low.lo..=low.hi).contains(&x), lo <= x && x < b);
                            assert_eq!((high.lo..=high.hi).contains(&x), b <= x && x <= hi);
                        }
                    }
                }
            }
        }
        let max = u128::MAX;
        let full = Interval { lo: 0, hi: max };
        assert_eq!(
            full.partition(max),
            Some([Interval { lo: 0, hi: max - 1 }, Interval { lo: max, hi: max }])
        );
        assert_eq!(full.partition(0), None);
    }

    #[test]
    fn exhaustive_small_intervals() {
        for limit in [3, 7, 15] {
            let intervals = (0..=limit).flat_map(|hi| (0..=hi).map(move |lo| Interval { lo, hi }));
            for a in intervals.clone() {
                for b in intervals.clone() {
                    for op in [Operation::Add, Operation::Sub, Operation::Mul] {
                        let result = select(Target::SIERRA, op, a, b, limit);
                        let mut exact = Interval { lo: limit, hi: 0 };
                        let mut safe = true;
                        for x in a.lo..=a.hi {
                            for y in b.lo..=b.hi {
                                let z = match op {
                                    Operation::Add => x + y,
                                    Operation::Sub => x.wrapping_sub(y),
                                    Operation::Mul => x * y,
                                };
                                safe &= z <= limit;
                                exact.lo = exact.lo.min(z);
                                exact.hi = exact.hi.max(z);
                            }
                        }
                        assert_eq!(result, safe.then_some(exact));
                    }
                }
            }
        }
    }
}
