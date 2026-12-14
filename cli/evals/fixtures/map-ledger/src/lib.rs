#![no_std]
//! Synthetic eval fixture: one Address-keyed balance map moved in a single call.
use soroban_sdk::{contract, contractimpl, contracttype, Address, Env, Map};

#[contracttype]
enum DataKey { Balances }

#[contract]
pub struct Ledger;

#[contractimpl]
impl Ledger {
    pub fn rebalance(env: Env, credit_to: Address, credit: i128, debit_from: Address, debit: i128) {
        let store = env.storage().persistent();
        let mut balances: Map<Address, i128> = store.get(&DataKey::Balances).unwrap();
        let credited = balances.get(credit_to.clone()).unwrap_or(0);
        balances.set(credit_to, credited + credit);
        let debited = balances.get(debit_from.clone()).unwrap_or(0);
        balances.set(debit_from, debited - debit);
        store.set(&DataKey::Balances, &balances);
    }
}
