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
            Operation::Mul => false,
        };
        (exact && dest.includes(out)).then_some(out)
    }
}

#[cfg(test)]
mod test {
    use super::*;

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
