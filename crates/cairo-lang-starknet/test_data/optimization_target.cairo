#[starknet::contract]
mod Policy {
    #[storage]
    struct Storage {}

    #[external(v0)]
    fn shift(self: @ContractState, x: u8) -> u8 {
        if x < 100 { x + 100 } else { x - 100 }
    }

    #[external(v0)]
    fn scale(self: @ContractState, x: u8) -> u32 {
        let y: u32 = x.into();
        y * 3
    }

    #[external(v0)]
    fn digits(self: @ContractState, x: u32) -> (u32, u32) {
        (x / 10, x % 10)
    }
}
