#![no_std]

use soroban_sdk::{contract, contractimpl, Address, BytesN, Env};

#[contract]
pub struct LedgerContext;

#[contractimpl]
impl LedgerContext {
    pub fn protocol(env: Env) -> u32 {
        env.ledger().protocol_version()
    }

    pub fn sequence(env: Env) -> u32 {
        env.ledger().sequence()
    }

    pub fn timestamp(env: Env) -> u64 {
        env.ledger().timestamp()
    }

    pub fn network_id(env: Env) -> BytesN<32> {
        env.ledger().network_id()
    }

    pub fn contract_address(env: Env) -> Address {
        env.current_contract_address()
    }

    pub fn max_live_until(env: Env) -> u32 {
        env.ledger().max_live_until_ledger()
    }

    pub fn max_ttl(env: Env) -> u32 {
        env.storage().max_ttl()
    }
}
