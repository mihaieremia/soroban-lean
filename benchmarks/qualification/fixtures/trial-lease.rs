#![no_std]
use soroban_sdk::{contract, contractimpl, Env};

#[contract]
pub struct Lease;

#[contractimpl]
impl Lease {
    pub fn save(env: Env, n: u32) {
        env.storage().temporary().set(&3u32, &n);
    }

    pub fn renew(env: Env) {
        env.storage().temporary().extend_ttl(&3u32, 1000, 5000);
    }

    pub fn seen(env: Env) -> bool {
        env.storage().temporary().has(&3u32)
    }

    pub fn clear(env: Env) {
        env.storage().temporary().remove(&3u32);
    }

    pub fn keep(env: Env, n: u32) {
        env.storage().persistent().set(&3u32, &n);
    }
}
