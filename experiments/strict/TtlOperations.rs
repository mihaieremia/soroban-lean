#![no_std]
use soroban_sdk::{contract, contractimpl, contracttype, Env};
#[contracttype]
pub enum DataKey { Amount }
#[contract]
pub struct Registry;
#[contractimpl]
impl Registry {
    pub fn renew(env: Env, threshold: u32, target: u32) {
        env.storage().persistent().extend_ttl(&DataKey::Amount, threshold, target)
    }

    pub fn renew_temp(env: Env, target: u32, threshold: u32) {
        env.storage().temporary().extend_ttl(&DataKey::Amount, threshold, target)
    }

    pub fn renew_limited(env: Env, target: u32, lo: u32, hi: u32) {
        env.storage().persistent().extend_ttl_with_limits(&DataKey::Amount, target, lo, hi)
    }

    pub fn renew_instance(env: Env, threshold: u32, target: u32) {
        env.storage().instance().extend_ttl(threshold, target)
    }

    pub fn renew_code(env: Env, target: u32, lo: u32, hi: u32) {
        env.storage().instance().extend_ttl_with_limits(target, lo, hi)
    }
}
