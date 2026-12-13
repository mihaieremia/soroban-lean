#![no_std]
// Synthetic state transitions for the accounting invariant. No authorization model.
use soroban_sdk::{contract, contractimpl, contracttype, Address, Env, Map};

#[contracttype]
enum DataKey {
    TotalShares,
    Balances,
}

#[contract]
pub struct Accounting;

#[contractimpl]
impl Accounting {
    pub fn initialize(env: Env) {
        let store = env.storage().persistent();
        let balances: Map<Address, u128> = Map::new(&env);
        store.set(&DataKey::TotalShares, &0u128);
        store.set(&DataKey::Balances, &balances);
    }

    pub fn deposit(env: Env, account: Address, amount: u128) {
        let store = env.storage().persistent();
        let total: u128 = store.get(&DataKey::TotalShares).unwrap();
        let mut balances: Map<Address, u128> = store.get(&DataKey::Balances).unwrap();
        let prior = balances.get(account.clone()).unwrap_or(0);
        balances.set(account, prior + amount);
        store.set(&DataKey::TotalShares, &(total + amount));
        store.set(&DataKey::Balances, &balances);
    }

    pub fn withdraw(env: Env, account: Address, amount: u128) {
        let store = env.storage().persistent();
        let total: u128 = store.get(&DataKey::TotalShares).unwrap();
        let mut balances: Map<Address, u128> = store.get(&DataKey::Balances).unwrap();
        let prior = balances.get(account.clone()).unwrap_or(0);
        balances.set(account, prior - amount);
        store.set(&DataKey::TotalShares, &(total - amount));
        store.set(&DataKey::Balances, &balances);
    }

    pub fn transfer(env: Env, from: Address, to: Address, amount: u128) {
        let store = env.storage().persistent();
        let mut balances: Map<Address, u128> = store.get(&DataKey::Balances).unwrap();
        let sender = balances.get(from.clone()).unwrap_or(0);
        balances.set(from, sender - amount);
        let receiver = balances.get(to.clone()).unwrap_or(0);
        balances.set(to, receiver + amount);
        store.set(&DataKey::Balances, &balances);
    }
}
