use salsa::{Database, Setter};

use super::arithmetic::Operation;

/// Operations an optimizer may introduce or evaluate on a backend. This
/// is a planning input. Final validation of the entire program is required,
/// since corelib and source code may require other operations directly.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct OptimizationTarget {
    /// A single range check for a fixed prefix of a span.
    pub multi_pop: bool,
    /// Expose a fixed-size snapshot inside a box without cloning its contents.
    pub box_snapshot: bool,
    /// Advance an immutable array snapshot and reassemble its span.
    pub cursor_pop: bool,
    /// Remove the last element from an immutable snapshot.
    pub cursor_pop_back: bool,
    /// Compare a measured slice extent against the requested split point.
    pub u32_eq: bool,
    /// Eliminate an exact frame's redundant header and slice proofs.
    pub exact_frame: bool,
    pub bounded_add: bool,
    pub bounded_sub: bool,
    pub bounded_mul: bool,
    pub const_as_immediate: bool,
    pub trim_min: bool,
    pub trim_max: bool,
    pub bounded_div_rem: bool,
    pub u128_div_rem: bool,
    pub u128_overflowing_sub: bool,
    pub u128_is_zero: bool,
    pub constrain: bool,
    pub downcast: bool,
    pub upcast: bool,
    pub fold_pedersen: bool,
    /// All existing libfuncs used for an exact u128 sum in the field.
    pub field_sum: bool,
    /// Field multiplication for bounded polynomials and weighted reductions.
    pub field_product: bool,
    /// Both directions of the signed conversion for a private accumulator.
    pub signed64_cast: bool,
    pub signed128_cast: bool,
    /// Additional operations for the shifted low limb and signed high difference.
    pub field_debit: bool,
    /// Upper bound on extra steps for a deferred operation and its operands.
    pub max_materializations: u32,
}

impl OptimizationTarget {
    /// A deferred binary expression and, at worst, one literal on the left.
    pub const SIERRA: Self = Self {
        multi_pop: true,
        box_snapshot: true,
        cursor_pop: true,
        cursor_pop_back: true,
        u32_eq: true,
        exact_frame: true,
        bounded_add: true,
        bounded_sub: true,
        bounded_mul: true,
        const_as_immediate: true,
        trim_min: true,
        trim_max: true,
        bounded_div_rem: true,
        u128_div_rem: true,
        u128_overflowing_sub: true,
        u128_is_zero: true,
        constrain: true,
        downcast: true,
        upcast: true,
        fold_pedersen: true,
        field_sum: true,
        field_product: true,
        signed64_cast: true,
        signed128_cast: true,
        field_debit: true,
        max_materializations: 2,
    };

    /// Derive the optimization subset from a backend's generic Sierra libfunc IDs.
    pub fn from_allowed(allows: impl Fn(&'static str) -> bool) -> Self {
        Self {
            multi_pop: allows("array_snapshot_multi_pop_front")
                && allows("unbox")
                && allows("struct_deconstruct"),
            box_snapshot: allows("box_forward_snapshot"),
            cursor_pop_back: allows("array_snapshot_pop_back"),
            cursor_pop: allows("array_snapshot_pop_front") && allows("struct_construct"),
            u32_eq: allows("u32_eq"),
            exact_frame: allows("u32_to_felt252")
                && allows("felt252_sub")
                && allows("felt252_is_zero"),
            bounded_add: allows("bounded_int_add"),
            bounded_sub: allows("bounded_int_sub"),
            bounded_mul: allows("bounded_int_mul"),
            const_as_immediate: allows("const_as_immediate"),
            trim_min: allows("bounded_int_trim_min"),
            trim_max: allows("bounded_int_trim_max"),
            bounded_div_rem: allows("bounded_int_div_rem"),
            u128_div_rem: allows("u128_safe_divmod"),
            u128_overflowing_sub: allows("u128_overflowing_sub"),
            u128_is_zero: allows("u128_is_zero"),
            constrain: allows("bounded_int_constrain"),
            downcast: allows("downcast"),
            upcast: allows("upcast"),
            fold_pedersen: allows("pedersen"),
            signed64_cast: allows("i64_to_felt252") && allows("i64_try_from_felt252"),
            signed128_cast: allows("i128_to_felt252") && allows("i128_try_from_felt252"),
            field_product: allows("felt252_mul") && allows("struct_construct"),
            field_sum: allows("u128_to_felt252")
                && allows("felt252_add")
                && allows("u128s_from_felt252"),
            field_debit: allows("felt252_sub") && allows("const_as_immediate"),
            ..Self::SIERRA
        }
    }

    /// Whether a target can destructure a group of adjacent span entries.
    pub fn supports_multi_pop(db: &dyn Database) -> bool {
        Self::get(db).multi_pop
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

    /// A checked u128 addition or subtraction costs 3 steps on success, 5 on failure,
    /// and one range check either way. The split costs 2 and 1 on success
    /// or 11 and 3 on failure. Require a strict range-check saving on
    /// success and no increase in either worst-case local resource.
    /// Early failure can still take longer after moving the check.
    pub(crate) fn prefers_field_sum(self, count: usize) -> bool {
        self.prefers_balance(count, count)
    }

    /// Price the chosen representation against the original checked chain.
    pub(crate) fn prefers_balance(self, count: usize, operations: usize) -> bool {
        let n = count as u128;
        let additions = operations as u128 * u128::from(self.max_materializations);
        self.field_sum && n >= 3 && additions + 2 <= 3 * n && additions + 11 <= 3 * n + 2
    }

    /// Local non-carrying arithmetic before joins and the shared
    /// expect wrapper. Each u256 addition requires both limb checks.
    /// The candidate adds one final carry and two splits. Even on a
    /// low carry, success uses at most 3 + 1 range checks.
    pub(crate) fn prefers_word_sum(self, count: usize) -> bool {
        let n = count as u128;
        self.field_sum
            && 2 * n > 4
            && (2 * n + 1) * u128::from(self.max_materializations) + 4 <= 6 * n
    }

    /// The debit plan uses up to four checks on success vs at least
    /// two per subtraction. Restrict it to Sierra-like materialization
    /// costs. This resource guard does not price early failures.
    pub(crate) fn prefers_word_debit(self, count: usize) -> bool {
        self.field_sum && self.field_debit && self.max_materializations <= 2 && count >= 3
    }

    /// A dynamic wide limb product and its verifier charge 24 steps and
    /// 9 range checks. Only target regions containing at least one such
    /// operation per output. One field split costs at most 11 steps and
    /// 3 checks. This local policy does not predict AP padding or inlining.
    pub(crate) fn prefers_word_product(self) -> bool {
        self.field_sum
            && self.field_product
            && self.const_as_immediate
            && self.upcast
            && self.max_materializations <= 2
    }

    /// A charge composed of full low limbs may need a three-check
    /// split and two checks for the retained subtraction. Require a
    /// strict improvement even on this high-carry success path.
    pub(crate) fn prefers_half_debit(self, count: usize) -> bool {
        self.field_sum && self.upcast && self.max_materializations <= 2 && count > 5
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
    fn signed_totals_require_both_directions_of_the_same_width() {
        for bits in 0..16 {
            let target = OptimizationTarget::from_allowed(|name| match name {
                "i64_to_felt252" => bits & 1 != 0,
                "i64_try_from_felt252" => bits & 2 != 0,
                "i128_to_felt252" => bits & 4 != 0,
                "i128_try_from_felt252" => bits & 8 != 0,
                _ => false,
            });
            assert_eq!(target.signed64_cast, bits & 3 == 3);
            assert_eq!(target.signed128_cast, bits & 12 == 12);
        }
    }

    #[test]
    fn frame_requires_field_operations() {
        for bits in 0..8 {
            let target = OptimizationTarget::from_allowed(|name| match name {
                "u32_to_felt252" => bits & 1 != 0,
                "felt252_sub" => bits & 2 != 0,
                "felt252_is_zero" => bits & 4 != 0,
                _ => false,
            });
            assert_eq!(target.exact_frame, bits == 7);
        }
    }

    #[test]
    fn cursor_conversion_requires_both_operations() {
        for bits in 0..16 {
            let target = OptimizationTarget::from_allowed(|name| match name {
                "u32_eq" => bits & 4 != 0,
                "array_snapshot_pop_front" => bits & 1 != 0,
                "array_snapshot_pop_back" => bits & 8 != 0,
                "struct_construct" => bits & 2 != 0,
                _ => false,
            });
            assert_eq!(target.cursor_pop, bits & 3 == 3);
            assert_eq!(target.cursor_pop_back, bits & 8 != 0);
            assert_eq!(target.u32_eq, bits & 4 != 0);
        }
    }

    #[test]
    fn word_products_require_the_entire_backend_and_cheap_materialization() {
        let names = [
            "u128_to_felt252",
            "felt252_add",
            "felt252_mul",
            "u128s_from_felt252",
            "struct_construct",
            "const_as_immediate",
            "upcast",
        ];
        assert!(OptimizationTarget::from_allowed(|s| names.contains(&s)).prefers_word_product());
        for missing in names {
            assert!(!OptimizationTarget::from_allowed(|s| s != missing).prefers_word_product());
        }
        let expensive =
            OptimizationTarget { max_materializations: 3, ..OptimizationTarget::SIERRA };
        assert!(!expensive.prefers_word_product());
    }

    #[test]
    fn field_sums_require_all_operations_and_cover_the_slow_branch() {
        for bits in 0..32 {
            let target = OptimizationTarget::from_allowed(|name| match name {
                "u128_to_felt252" => bits & 1 != 0,
                "felt252_add" => bits & 2 != 0,
                "u128s_from_felt252" => bits & 4 != 0,
                "felt252_sub" => bits & 8 != 0,
                "const_as_immediate" => bits & 16 != 0,
                _ => false,
            });
            for n in 0..=16 {
                assert_eq!(target.prefers_field_sum(n), bits & 7 == 7 && n >= 9);
                assert_eq!(target.prefers_word_sum(n), bits & 7 == 7 && n >= 3);
                assert_eq!(target.prefers_word_debit(n), bits == 31 && n >= 3);
            }
        }
        let expensive =
            OptimizationTarget { max_materializations: 3, ..OptimizationTarget::SIERRA };
        assert!(!expensive.prefers_field_sum(usize::MAX));
        assert!(!expensive.prefers_word_sum(usize::MAX));
        assert!(!expensive.prefers_word_debit(usize::MAX));
    }

    #[test]
    fn split_debit_requires_a_strict_range_check_saving() {
        for bits in 0..4 {
            for cost in 0..4 {
                let target = OptimizationTarget {
                    field_sum: bits & 1 != 0,
                    upcast: bits & 2 != 0,
                    max_materializations: cost,
                    ..OptimizationTarget::SIERRA
                };
                for n in 0..=256 {
                    assert_eq!(target.prefers_half_debit(n), bits == 3 && cost <= 2 && n >= 6);
                }
            }
        }
    }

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
