#![no_std]
//! Synthetic eval fixture: a spender moves balance it was allowed to move.
use soroban_sdk::{contract, contractimpl, contracttype, Address, Env, Map};

#[contracttype]
enum DataKey { Balances, Allowance(Address, Address) }

#[contract]
pub struct Ledger;

#[contractimpl]
impl Ledger {
    /// `spender` moves `amount` from `from` to `to` within the allowance `from` granted it.
    pub fn transfer_from(env: Env, spender: Address, from: Address, to: Address, amount: i128) {
        spender.require_auth();
        assert!(amount > 0);
        let store = env.storage().persistent();
        let slot = DataKey::Allowance(from.clone(), spender);
        let allowed: i128 = store.get(&slot).unwrap_or(0);
        assert!(allowed >= amount);
        store.set(&slot, &(allowed - amount));
        let mut balances: Map<Address, i128> = store.get(&DataKey::Balances).unwrap();
        let source = balances.get(from.clone()).unwrap_or(0);
        assert!(source >= amount);
        balances.set(from, source - amount);
        let target = balances.get(to.clone()).unwrap_or(0);
        balances.set(to, target + amount);
        store.set(&DataKey::Balances, &balances);
    }
}
