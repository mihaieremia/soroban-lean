#![no_std]
use soroban_sdk::{contract, contractimpl, Address, Env};
#[contract]
pub struct Planner;
fn store(env: &Env, key: &Address, amount: &u32) {
    env.storage().persistent().set(key, amount);
}
fn load(env: &Env, key: &Address) -> Option<u32> {
    env.storage().persistent().get(key)
}
#[contractimpl]
impl Planner {
    pub fn renew(env: Env, k: Address, t: u32, n: u32) {
        env.storage().temporary().extend_ttl(&k, t, n);
    }
    pub fn save(env: Env, k: Address, v: u32) {
        store(&env, &k, &v);
    }
    pub fn read(env: Env, k: Address) -> Option<u32> {
        load(&env, &k)
    }
    pub fn fill(env: Env, k: Address, v: u32) -> u32 {
        env.storage()
            .persistent()
            .update(&k, |old: Option<u32>| old.unwrap_or(v))
    }
    pub fn replace(env: Env, k: Address, v: u32) -> u32 {
        env.storage().persistent().update(&k, |_old: Option<u32>| v)
    }
    pub fn conditional(env: Env, k: Address, v: u32) -> Result<u32, soroban_sdk::Error> {
        env.storage()
            .persistent()
            .try_update(&k, |old: Option<u32>| Ok(old.unwrap_or(v)))
    }
    pub fn limited(env: Env, k: Address, t: u32, lo: u32, hi: u32) {
        env.storage()
            .persistent()
            .extend_ttl_with_limits(&k, t, lo, hi);
    }
}
