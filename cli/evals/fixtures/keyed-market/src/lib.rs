#![no_std]
//! Synthetic eval fixture: each asset's market entry keeps a cash balance.
//! `deposit` adds an argument to the cash. `withdraw` removes a net amount that
//! the method computes, so a draft about it depends on a computed local.
use soroban_sdk::{contract, contractimpl, contracttype, Address, Env};

#[contracttype]
#[derive(Clone)]
pub struct Market {
    pub cash: i128,
    pub supplied: i128,
}

#[contracttype]
pub enum DataKey {
    Market(Address),
}

#[contract]
pub struct Pool;

#[contractimpl]
impl Pool {
    /// Add `amount` to the asset's cash.
    pub fn deposit(e: Env, asset: Address, amount: i128) {
        let key = DataKey::Market(asset);
        let mut market: Market = e.storage().persistent().get(&key).unwrap();
        market.cash = market.cash.checked_add(amount).unwrap();
        e.storage().persistent().set(&key, &market);
    }

    /// Remove `amount` less a fee of one hundredth from the asset's cash.
    pub fn withdraw(e: Env, asset: Address, amount: i128) {
        let key = DataKey::Market(asset);
        let mut market: Market = e.storage().persistent().get(&key).unwrap();
        let fee = amount / 100;
        let net = amount.checked_sub(fee).unwrap();
        market.cash = market.cash.checked_sub(net).unwrap();
        e.storage().persistent().set(&key, &market);
    }
}
