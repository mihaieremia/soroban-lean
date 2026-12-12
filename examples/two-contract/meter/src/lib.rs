#![no_std]

use soroban_sdk::{contract, contractimpl, symbol_short, Env, Symbol};

const TOTAL: Symbol = symbol_short!("TOTAL");

#[contract]
pub struct Meter;

#[contractimpl]
impl Meter {
    pub fn total(env: Env) -> u32 {
        env.storage().instance().get(&TOTAL).unwrap_or(0)
    }

    pub fn add(env: Env, delta: u32) -> u32 {
        let next = Self::total(env.clone()).checked_add(delta).unwrap();
        env.storage().instance().set(&TOTAL, &next);
        next
    }
}
