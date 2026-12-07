//! Zero-drift `&mut impl SorobanHost` abstraction for Aeneas-verifiable Soroban contracts.
//!
//! Contracts factored against `SorobanHost` run verbatim in production via a thin
//! `soroban_sdk::Env` adapter and extract directly via Charon + Aeneas into Lean 4,
//! where `SorobanLeanAeneas` binds every host method to `SorobanLean.Host.LedgerState`.
#![no_std]

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ContractError {
    pub code: u32,
}

impl ContractError {
    pub const fn new(code: u32) -> Self {
        Self { code }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Durability {
    Temporary,
    Persistent,
    Instance,
}

/// Pure host surface over explicit `&mut self` state for Aeneas extraction.
pub trait SorobanHost {
    type Address: Clone + Eq;
    type Symbol: Clone + Eq;
    type Bytes: Clone;
    type Val: Clone;
    type I256: Clone + PartialOrd;
    type U256: Clone + PartialOrd;

    // -- Authorization --
    fn require_auth(&mut self, addr: &Self::Address);
    fn require_auth_for_args(&mut self, addr: &Self::Address, args: &[Self::Val]);

    // -- Storage --
    fn storage_has(&self, durability: Durability, key: &Self::Val) -> bool;
    fn storage_get(&self, durability: Durability, key: &Self::Val) -> Option<Self::Val>;
    fn storage_set(&mut self, durability: Durability, key: &Self::Val, val: &Self::Val);
    fn storage_remove(&mut self, durability: Durability, key: &Self::Val);
    fn extend_ttl(&mut self, durability: Durability, key: &Self::Val, threshold: u32, extend_to: u32);
    fn extend_instance_ttl(&mut self, threshold: u32, extend_to: u32);

    // -- Events --
    fn emit_event(&mut self, topics: &[Self::Val], data: &Self::Val);

    // -- Ledger context --
    fn current_contract_address(&self) -> Self::Address;
    fn ledger_sequence(&self) -> u32;
    fn ledger_timestamp(&self) -> u64;

    // -- SAC / SEP-41 Token operations --
    fn token_balance(&mut self, token: &Self::Address, account: &Self::Address) -> i128;
    fn token_allowance(
        &mut self,
        token: &Self::Address,
        owner: &Self::Address,
        spender: &Self::Address,
    ) -> i128;
    fn token_transfer(
        &mut self,
        token: &Self::Address,
        from: &Self::Address,
        to: &Self::Address,
        amount: i128,
    );
    fn try_token_transfer(
        &mut self,
        token: &Self::Address,
        from: &Self::Address,
        to: &Self::Address,
        muxed_id: Option<u64>,
        amount: i128,
    ) -> Result<(), ContractError>;
    fn token_transfer_from(
        &mut self,
        token: &Self::Address,
        spender: &Self::Address,
        from: &Self::Address,
        to: &Self::Address,
        amount: i128,
    );
    fn token_mint(
        &mut self,
        token: &Self::Address,
        to: &Self::Address,
        amount: i128,
    );
    fn token_burn(
        &mut self,
        token: &Self::Address,
        from: &Self::Address,
        amount: i128,
    );

    // -- Cross-contract invocation --
    fn invoke_contract(
        &mut self,
        contract: &Self::Address,
        func: &Self::Symbol,
        args: &[Self::Val],
    ) -> Self::Val;
    fn try_invoke_contract(
        &mut self,
        contract: &Self::Address,
        func: &Self::Symbol,
        args: &[Self::Val],
    ) -> Result<Self::Val, ContractError>;

    // -- 256-bit arithmetic --
    fn i256_from_i128(&self, v: i128) -> Self::I256;
    fn i256_to_i128(&self, v: &Self::I256) -> Option<i128>;
    fn i256_add(&self, a: &Self::I256, b: &Self::I256) -> Self::I256;
    fn i256_sub(&self, a: &Self::I256, b: &Self::I256) -> Self::I256;
    fn i256_mul(&self, a: &Self::I256, b: &Self::I256) -> Self::I256;
    fn i256_div(&self, a: &Self::I256, b: &Self::I256) -> Self::I256;
    fn i256_rem_euclid(&self, a: &Self::I256, b: &Self::I256) -> Self::I256;

    fn u256_from_u128(&self, v: u128) -> Self::U256;
    fn u256_to_u128(&self, v: &Self::U256) -> Option<u128>;
    fn u256_add(&self, a: &Self::U256, b: &Self::U256) -> Self::U256;
    fn u256_sub(&self, a: &Self::U256, b: &Self::U256) -> Self::U256;
    fn u256_mul(&self, a: &Self::U256, b: &Self::U256) -> Self::U256;
    fn u256_div(&self, a: &Self::U256, b: &Self::U256) -> Self::U256;
    fn u256_rem_euclid(&self, a: &Self::U256, b: &Self::U256) -> Self::U256;

    // -- Abort --
    fn panic_with_error(&self, code: u32) -> !;
}
