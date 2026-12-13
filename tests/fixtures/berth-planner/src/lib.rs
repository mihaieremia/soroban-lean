#![no_std]
use soroban_sdk::{contract, contractimpl, Address, Env};

#[contract]
pub struct BerthPlanner;

#[contractimpl]
impl BerthPlanner {
    pub fn load(_env: Env, requested: u32, available: u32) -> u32 {
        if available < requested { available } else { requested }
    }

    pub fn spaces(_env: Env, booked: u32, capacity: u32) -> u32 {
        if booked >= capacity { 0 } else { capacity - booked }
    }

    pub fn handling(_env: Env, base: u32, containers: u32) -> u32 {
        base + containers * 2
    }

    pub fn reserve(env: Env, carrier: Address, count: u32) {
        carrier.require_auth();
        env.storage().persistent().set(&carrier, &count);
    }

    pub fn reserved(env: Env, carrier: Address) -> u32 {
        env.storage().persistent().get(&carrier).unwrap_or(0)
    }
}
