#![no_std]
//! Synthetic eval fixture: an administrator configures a protocol fee.
use soroban_sdk::{contract, contractimpl, contracttype, Address, Env};

#[contracttype]
enum DataKey { Admin, FeeBps }

#[contract]
pub struct Config;

#[contractimpl]
impl Config {
    /// Record the administrator once.
    pub fn initialize(env: Env, admin: Address) {
        admin.require_auth();
        let store = env.storage().instance();
        assert!(!store.has(&DataKey::Admin));
        store.set(&DataKey::Admin, &admin);
    }

    /// Set the fee charged on every swap, in basis points. Administrator only.
    pub fn set_fee_bps(env: Env, fee_bps: u32) {
        let store = env.storage().instance();
        let admin: Address = store.get(&DataKey::Admin).unwrap();
        admin.require_auth();
        assert!(fee_bps <= 10_000);
        store.set(&DataKey::FeeBps, &fee_bps);
    }
}
