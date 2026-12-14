#![no_std]
//! Synthetic eval fixture: deposits of one token are credited to the depositor.
use soroban_sdk::{contract, contractimpl, contracttype, token, Address, Env, Map};

#[contracttype]
enum DataKey { Token, Credits }

#[contract]
pub struct Pool;

#[contractimpl]
impl Pool {
    /// Record the accepted token once.
    pub fn initialize(env: Env, asset: Address) {
        let store = env.storage().instance();
        assert!(!store.has(&DataKey::Token));
        store.set(&DataKey::Token, &asset);
    }

    /// Pull `amount` of the pool token from `from`, credit it and return the credited amount.
    pub fn deposit(env: Env, from: Address, amount: i128) -> i128 {
        from.require_auth();
        assert!(amount > 0);
        let asset: Address = env.storage().instance().get(&DataKey::Token).unwrap();
        let client = token::Client::new(&env, &asset);
        let this = env.current_contract_address();
        let before = client.balance(&this);
        client.transfer(&from, &this, &amount);
        let received = client.balance(&this) - before;
        let store = env.storage().persistent();
        let mut credits: Map<Address, i128> = store.get(&DataKey::Credits).unwrap_or(Map::new(&env));
        let held = credits.get(from.clone()).unwrap_or(0);
        credits.set(from, held + received);
        store.set(&DataKey::Credits, &credits);
        received
    }
}
