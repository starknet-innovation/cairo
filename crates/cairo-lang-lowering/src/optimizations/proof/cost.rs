use salsa::{Database, Setter};

use super::arithmetic::Operation;

/// Operations an optimizer may introduce or evaluate on a backend. This
/// is a planning input. Final validation of the entire program is required,
/// since corelib and source code may require other operations directly.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct OptimizationTarget {
    pub bounded_add: bool,
    pub bounded_sub: bool,
    pub bounded_mul: bool,
    pub bounded_div_rem: bool,
    pub u128_div_rem: bool,
    pub u128_is_zero: bool,
    pub constrain: bool,
    pub downcast: bool,
    pub upcast: bool,
    pub fold_pedersen: bool,
    /// Upper bound on extra steps for a deferred operation and its operands.
    pub max_materializations: u32,
}

impl OptimizationTarget {
    /// A deferred binary expression and, at worst, one literal on the left.
    pub const SIERRA: Self = Self {
        bounded_add: true,
        bounded_sub: true,
        bounded_mul: true,
        bounded_div_rem: true,
        u128_div_rem: true,
        u128_is_zero: true,
        constrain: true,
        downcast: true,
        upcast: true,
        fold_pedersen: true,
        max_materializations: 2,
    };

    /// Derive the optimization subset from a backend's generic Sierra libfunc IDs.
    pub fn from_allowed(allows: impl Fn(&'static str) -> bool) -> Self {
        Self {
            bounded_add: allows("bounded_int_add"),
            bounded_sub: allows("bounded_int_sub"),
            bounded_mul: allows("bounded_int_mul"),
            bounded_div_rem: allows("bounded_int_div_rem"),
            u128_div_rem: allows("u128_safe_divmod"),
            u128_is_zero: allows("u128_is_zero"),
            constrain: allows("bounded_int_constrain"),
            downcast: allows("downcast"),
            upcast: allows("upcast"),
            fold_pedersen: allows("pedersen"),
            ..Self::SIERRA
        }
    }

    pub(crate) fn get(db: &dyn Database) -> Self {
        target_input(db).target(db)
    }

    /// Set the policy for this database revision, after dropping any snapshots.
    pub fn install(self, db: &mut dyn Database) {
        if Self::get(db) != self {
            target_input(db).set_target(db).to(self);
        }
    }

    /// Local costs on the successful path, excluding shared operands and downstream uses.
    /// See uint_libfunc_cost and u128_libfunc_cost in cairo-lang-sierra-gas.
    pub(super) fn prefers_bounded(self, op: Operation, limit: u128) -> bool {
        let (supported, checked_steps) = match op {
            Operation::Add => (self.bounded_add, if limit == u128::MAX { 3 } else { 4 }),
            Operation::Sub => (self.bounded_sub, 3),
            // The original wide multiply is deferred. Its unsigned downcast
            // has only an upper failure edge and costs three steps plus a check.
            Operation::Mul => (self.bounded_mul, 3),
        };
        // Each checked operation also needs a range check. Bounded arithmetic
        // and upcast need none. Require strict improvement in both resources.
        self.upcast && supported && self.max_materializations < checked_steps
    }

    /// Successful path of a monotone chain, including one directional
    /// downcast. Require no extra steps and strictly fewer range checks.
    /// This does not price branch padding or an early failure.
    pub(crate) fn prefers_fusion(self, op: Operation, count: usize) -> bool {
        let (enabled, checked, cast) = match op {
            Operation::Add => (self.bounded_add, 4, 3),
            Operation::Sub => (self.bounded_sub, 3, 2),
            Operation::Mul => return false,
        };
        let n = count as u128;
        self.downcast
            && enabled
            && n >= 2
            && n * u128::from(self.max_materializations) + cast <= n * checked
    }

    /// Limit the witnesses exposed to consumers before they can depend on
    /// virtual SSA values. One downcast can expose only one arm. Break ties
    /// in favor of the low arm. Dead witnesses are pruned after planning.
    pub(crate) fn witnesses(self, [low, high]: [usize; 2]) -> [bool; 2] {
        if !self.upcast {
            [false, false]
        } else if self.constrain {
            [low != 0, high != 0]
        } else if self.downcast {
            [low != 0 && low >= high, high > low]
        } else {
            [false, false]
        }
    }
}

#[salsa::input]
struct TargetInput {
    #[returns(copy)]
    target: OptimizationTarget,
}

#[salsa::tracked(returns(copy))]
fn target_input(db: &dyn Database) -> TargetInput {
    TargetInput::new(db, OptimizationTarget::SIERRA)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn plan_only_available_witnesses() {
        for bits in 0..8 {
            let target = OptimizationTarget {
                upcast: bits & 1 != 0,
                constrain: bits & 2 != 0,
                downcast: bits & 4 != 0,
                ..OptimizationTarget::SIERRA
            };
            for a in 0..=4 {
                for b in 0..=4 {
                    let [l, h] = target.witnesses([a, b]);
                    assert!(!l || a > 0);
                    assert!(!h || b > 0);
                    assert!(!(l && h) || target.constrain);
                    let expected = if !target.upcast {
                        0
                    } else if target.constrain {
                        a + b
                    } else if target.downcast {
                        a.max(b)
                    } else {
                        0
                    };
                    assert_eq!(usize::from(l) * a + usize::from(h) * b, expected);
                }
            }
        }
    }

    #[test]
    fn costs_and_capabilities_are_independent() {
        for bits in 0..16 {
            for steps in 0..=5 {
                let target = OptimizationTarget {
                    upcast: bits & 1 != 0,
                    bounded_add: bits & 2 != 0,
                    bounded_sub: bits & 4 != 0,
                    bounded_mul: bits & 8 != 0,
                    max_materializations: steps,
                    ..OptimizationTarget::SIERRA
                };
                for (op, mask) in [(Operation::Add, 3), (Operation::Sub, 5), (Operation::Mul, 9)] {
                    assert_eq!(
                        target.prefers_bounded(op, u128::MAX),
                        bits & mask == mask && steps < 3
                    );
                    let cost = if op == Operation::Add { 4 } else { 3 };
                    assert_eq!(
                        target.prefers_bounded(op, 255),
                        bits & mask == mask && steps < cost
                    );
                }
            }
        }
    }
}
