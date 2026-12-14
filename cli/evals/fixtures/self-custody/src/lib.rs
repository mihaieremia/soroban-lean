#![no_std]
//! Synthetic eval fixture: a pool records deposits of any token in a reserve map.
//! The payer is not authorized here, so it may be the pool itself: the transfer is
//! then a self-move that leaves custody unchanged while the reserve still grows.
use soroban_sdk::{contract, contractimpl, contracttype, token, Address, Env, Map};

#[contracttype]
enum DataKey { Reserves }

pub fn pull(e: &Env, asset: &Address, from: &Address, amount: i128) {
    token::Client::new(e, asset).transfer(from, &e.current_contract_address(), &amount);
}

#[contract]
pub struct Pool;

#[contractimpl]
impl Pool {
    /// Pull `amount` of `asset` from `from` into the pool and add it to the asset's reserve.
    pub fn deposit(e: Env, from: Address, asset: Address, amount: i128) {
        assert!(amount > 0);
        let store = e.storage().persistent();
        let mut reserves: Map<Address, i128> = store.get(&DataKey::Reserves).unwrap();
        let held = reserves.get(asset.clone()).unwrap_or(0);
        pull(&e, &asset, &from, amount);
        reserves.set(asset, held + amount);
        store.set(&DataKey::Reserves, &reserves);
    }
}
