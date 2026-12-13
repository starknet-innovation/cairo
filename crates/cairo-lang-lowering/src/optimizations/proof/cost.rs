use super::arithmetic::Operation;

/// Local costs for the successful path, excluding common operands and downstream uses.
/// See uint_libfunc_cost and u128_libfunc_cost in cairo-lang-sierra-gas.
#[derive(Clone, Copy)]
pub(crate) struct Target {
    pub bounded_arithmetic: bool,
    pub max_materializations: u32,
}

impl Target {
    // A deferred binary expression and, at worst, one literal on the left.
    pub(crate) const SIERRA: Self = Self { bounded_arithmetic: true, max_materializations: 2 };

    pub(super) fn prefers_bounded(self, op: Operation, limit: u128) -> bool {
        let checked_steps = match op {
            Operation::Add if limit != u128::MAX => 4,
            // The original wide multiply is deferred. Its unsigned downcast
            // has only an upper failure edge and costs three steps plus a check.
            Operation::Mul | Operation::Sub | Operation::Add => 3,
        };
        // Checked operations also use one range check. Bounded add/sub and upcast use
        // none. Require strict improvement in both resources without gas weights.
        self.bounded_arithmetic && self.max_materializations < checked_steps
    }
}
