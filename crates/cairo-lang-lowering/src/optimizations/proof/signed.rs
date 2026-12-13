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
