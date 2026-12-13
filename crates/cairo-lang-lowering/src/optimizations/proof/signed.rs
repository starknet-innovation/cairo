//! Inclusive integer bounds before any field encoding. A host overflow
//! means the result is outside every supported signed target.
use super::{Operation, Target};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Signed {
    pub lo: i128,
    pub hi: i128,
}

impl Signed {
    pub(crate) fn hull(self, other: Self) -> Self {
        Self { lo: self.lo.min(other.lo), hi: self.hi.max(other.hi) }
    }

    pub(crate) fn includes(self, other: Self) -> bool {
        self.lo <= other.lo && other.lo <= other.hi && other.hi <= self.hi
    }

    /// A zero-based total after at most `count` additions or subtractions.
    /// Include shorter prefixes and never rely on cancellation between terms.
    pub(crate) fn prefixes(self, op: Operation, count: u128) -> Option<Self> {
        let count = i128::try_from(count).ok()?;
        if self.lo > self.hi || count == 0 {
            return None;
        }
        let (lo, hi) = match op {
            Operation::Add => (self.lo, self.hi),
            Operation::Sub => (self.hi.checked_neg()?, self.lo.checked_neg()?),
            Operation::Mul => return None,
        };
        Some(Self { lo: lo.min(0).checked_mul(count)?, hi: hi.max(0).checked_mul(count)? })
    }

    pub(crate) fn plan(self, op: Operation, rhs: Self, dest: Self, target: Target) -> Option<Self> {
        if !target.upcast
            || target.max_materializations > 2
            || !dest.includes(self)
            || !dest.includes(rhs)
        {
            return None;
        }
        let out = match op {
            Operation::Add if target.bounded_add => {
                Self { lo: self.lo.checked_add(rhs.lo)?, hi: self.hi.checked_add(rhs.hi)? }
            }
            Operation::Sub if target.bounded_sub => {
                Self { lo: self.lo.checked_sub(rhs.hi)?, hi: self.hi.checked_sub(rhs.lo)? }
            }
            Operation::Mul if target.bounded_mul => {
                let corners = [
                    self.lo.checked_mul(rhs.lo)?,
                    self.lo.checked_mul(rhs.hi)?,
                    self.hi.checked_mul(rhs.lo)?,
                    self.hi.checked_mul(rhs.hi)?,
                ];
                Self { lo: *corners.iter().min()?, hi: *corners.iter().max()? }
            }
            _ => return None,
        };
        // Reconstruct both endpoints without using the forward operators.
        let exact = match op {
            Operation::Add => {
                out.lo.checked_sub(rhs.lo) == Some(self.lo)
                    && out.hi.checked_sub(rhs.hi) == Some(self.hi)
            }
            Operation::Sub => {
                out.lo.checked_add(rhs.hi) == Some(self.lo)
                    && out.hi.checked_add(rhs.lo) == Some(self.hi)
            }
            Operation::Mul => {
                // Check each claimed corner through division and remainder.
                // MIN / -1 cannot certify a representable factor.
                let mut seen_lo = false;
                let mut seen_hi = false;
                for x in [self.lo, self.hi] {
                    for y in [rhs.lo, rhs.hi] {
                        let p = x.checked_mul(y)?;
                        if p < out.lo
                            || p > out.hi
                            || (if x == 0 {
                                p != 0
                            } else {
                                p.checked_div(x)? != y || p.checked_rem(x)? != 0
                            })
                        {
                            return None;
                        }
                        seen_lo |= p == out.lo;
                        seen_hi |= p == out.hi;
                    }
                }
                seen_lo && seen_hi
            }
        };
        (exact && dest.includes(out)).then_some(out)
    }
}

#[cfg(test)]
mod test {
    use super::*;

    #[test]
    fn every_prefix_including_final_charge_and_both_signs() {
        let full = Signed { lo: i128::MIN, hi: i128::MAX };
        let width = Signed { lo: i64::MIN.into(), hi: i64::MAX.into() };
        let input = Signed { lo: i32::MIN.into(), hi: i32::MAX.into() };
        let count = 1_u128 << 32;
        let additions = input.prefixes(Operation::Add, count).unwrap();
        let subtractions = input.prefixes(Operation::Sub, count).unwrap();
        assert!(width.includes(additions));
        assert_eq!(additions.lo, width.lo);
        assert_eq!(subtractions.hi, width.hi + 1);
        assert!(!width.includes(subtractions));
        assert!(width.includes(input.prefixes(Operation::Sub, count - 1).unwrap()));
        assert_eq!(full.prefixes(Operation::Add, 1), Some(full));
        assert_eq!(full.prefixes(Operation::Sub, 1), None);
        assert_eq!(full.prefixes(Operation::Add, 2), None);
        assert_eq!(input.prefixes(Operation::Mul, 1), None);
        assert_eq!(input.prefixes(Operation::Add, 0), None);
        assert_eq!(
            Signed { lo: -7, hi: -3 }.prefixes(Operation::Add, 3),
            Some(Signed { lo: -21, hi: 0 })
        );
        assert_eq!(
            Signed { lo: -7, hi: -3 }.prefixes(Operation::Sub, 3),
            Some(Signed { lo: 0, hi: 21 })
        );
    }

    #[test]
    fn exact_corners_across_zero() {
        let a = Signed { lo: -128, hi: 127 };
        let b = Signed { lo: -3, hi: 7 };
        let out = Signed { lo: -896, hi: 889 };
        assert_eq!(a.plan(Operation::Mul, b, out, Target::SIERRA), Some(out));
        assert_eq!(a.plan(Operation::Mul, b, Signed { lo: -895, ..out }, Target::SIERRA), None);
        assert_eq!(b.plan(Operation::Mul, a, Signed { hi: 888, ..out }, Target::SIERRA), None);
        for target in [
            Target { bounded_mul: false, ..Target::SIERRA },
            Target { upcast: false, ..Target::SIERRA },
        ] {
            assert_eq!(a.plan(Operation::Mul, b, out, target), None);
        }
        let wide = Signed { lo: i128::MIN, hi: i128::MAX };
        assert_eq!(
            wide.plan(Operation::Mul, Signed { lo: -1, hi: -1 }, wide, Target::SIERRA),
            None
        );
        let zero = Signed { lo: 0, hi: 0 };
        assert_eq!(zero.plan(Operation::Mul, wide, wide, Target::SIERRA), Some(zero));
    }

    #[test]
    fn reject_endpoint_overflow_in_both_directions() {
        let wide = Signed { lo: i128::MIN, hi: i128::MAX };
        let target = Target::SIERRA;
        for op in [Operation::Add, Operation::Sub] {
            for v in [-1, 1] {
                assert_eq!(wide.plan(op, Signed { lo: v, hi: v }, wide, target), None);
            }
        }
        let a = Signed { lo: -128, hi: 127 };
        let b = Signed { lo: -7, hi: 3 };
        let result = Signed { lo: -131, hi: 134 };
        assert_eq!(a.plan(Operation::Sub, b, result, target), Some(result));
        assert_eq!(a.plan(Operation::Sub, b, Signed { lo: -130, ..result }, target), None);
        assert_eq!(a.plan(Operation::Sub, b, Signed { hi: 133, ..result }, target), None);
        assert_eq!(a.plan(Operation::Add, b, wide, target), Some(Signed { lo: -135, hi: 130 }));
        assert_eq!(a.plan(Operation::Sub, b, wide, Target { bounded_sub: false, ..target }), None);
        assert_eq!(a.plan(Operation::Add, b, wide, Target { bounded_add: false, ..target }), None);
    }
}
