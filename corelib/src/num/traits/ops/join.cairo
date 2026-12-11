//! Join two unsigned words of equal width into a wider word.

/// Constructs a wider unsigned integer from its high and low halves.
///
/// `Join::join(0x12_u8, 0x34_u8)` returns `0x1234_u16`.
pub trait Join<T> {
    /// The unsigned integer type with twice the width of each half.
    type Full;

    /// Joins the high and low halves, in that order.
    fn join(high: T, low: T) -> Self::Full;
}

mod internal {
    #[feature("bounded-int-utils")]
    use crate::internal::bounded_int::{AddHelper, BoundedInt, MulHelper, UnitInt, add, mul, upcast};

    impl Scale<
        Half, const FACTOR: felt252, const HIGH_MAX: felt252,
    > of MulHelper<Half, UnitInt<FACTOR>> {
        type Result = BoundedInt<0, HIGH_MAX>;
    }

    impl AddLow<
        Half, const HIGH_MAX: felt252, const FULL_MAX: felt252,
    > of AddHelper<BoundedInt<0, HIGH_MAX>, Half> {
        type Result = BoundedInt<0, FULL_MAX>;
    }

    pub impl Impl<
        Half,
        Full,
        const FACTOR: felt252,
        const FACTOR_VALUE: UnitInt<FACTOR>,
        const HIGH_MAX: felt252,
        const FULL_MAX: felt252,
    > of super::Join<Half> {
        type Full = Full;

        #[inline(always)]
        fn join(high: Half, low: Half) -> Full {
            let scaled = mul::<
                Half, UnitInt<FACTOR>, Scale<Half, FACTOR, HIGH_MAX>,
            >(high, FACTOR_VALUE);
            upcast(add::<_, Half, AddLow<Half, HIGH_MAX, FULL_MAX>>(scaled, low))
        }
    }
}

impl U8Join = internal::Impl<u8, u16, 0x100, 0x100, 0xff00, 0xffff>;
impl U16Join = internal::Impl<u16, u32, 0x10000, 0x10000, 0xffff0000, 0xffffffff>;
impl U32Join =
    internal::Impl<u32, u64, 0x100000000, 0x100000000, 0xffffffff00000000, 0xffffffffffffffff>;
impl U64Join =
    internal::Impl<
        u64,
        u128,
        0x10000000000000000,
        0x10000000000000000,
        0xffffffffffffffff0000000000000000,
        0xffffffffffffffffffffffffffffffff,
    >;
