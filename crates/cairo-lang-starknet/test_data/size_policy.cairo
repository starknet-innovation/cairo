#[starknet::contract]
mod Mixed {
    #[storage]
    struct Storage {}

    fn accumulate(n: u32, a: u64, b: u64, total: u64) -> u64 {
        if n == 0 {
            return total;
        }
        let width: u32 = (a + b).try_into().unwrap();
        accumulate(n - 1, a, b, total + width.into())
    }

    #[external(v0)]
    fn narrow(self: @ContractState, n: u32, a: u8, b: u16, total: u64) -> u64 {
        accumulate(n, a.into(), b.into(), total)
    }

    #[external(v0)]
    fn wide(self: @ContractState, n: u32, a: u64, b: u64, total: u64) -> u64 {
        accumulate(n, a, b, total)
    }
}
