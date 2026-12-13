#![no_std]
use soroban_sdk::{contract, contractimpl, Env};

#[contract]
pub struct Silo;

#[contractimpl]
impl Silo {
    pub fn seed(env: Env, grain: u32) {
        env.storage().persistent().set(&1u32, &grain);
    }

    pub fn increase(env: Env, grain: u32) {
        let s = env.storage().persistent();
        let old: u32 = s.get(&1u32).unwrap_or(0);
        s.set(&1u32, &(old + grain));
    }

    pub fn sample(env: Env) -> u32 {
        env.storage().persistent().get(&1u32).unwrap_or(0)
    }

    pub fn move_out(env: Env, grain: u32) {
        let s = env.storage().persistent();
        let old: u32 = s.get(&1u32).unwrap();
        let shipped: u32 = s.get(&2u32).unwrap_or(0);
        s.set(&1u32, &(old - grain));
        s.set(&2u32, &(shipped + grain));
    }

    pub fn shipped(env: Env) -> u32 {
        env.storage().persistent().get(&2u32).unwrap_or(0)
    }
}
