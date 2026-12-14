#![no_std]
use soroban_sdk::{contract, contractimpl, contracttype, Env};
#[contracttype]
pub enum DataKey { Amount }
#[contract]
pub struct Registry;
#[contractimpl]
impl Registry {
    pub fn save_and_renew(env: Env, amount: i128, threshold: u32, target: u32, lo: u32, hi: u32) {
        let store = env.storage().persistent();
        store.set(&DataKey::Amount, &amount);
        store.extend_ttl(&DataKey::Amount, threshold, target);
        store.extend_ttl_with_limits(&DataKey::Amount, target, lo, hi);
    }

    pub fn save_temp(env: Env, amount: i128, target: u32, threshold: u32) {
        let store = env.storage().temporary();
        store.set(&DataKey::Amount, &amount);
        store.extend_ttl(&DataKey::Amount, threshold, target);
        store.extend_ttl(&DataKey::Amount, target, target);
    }
}
