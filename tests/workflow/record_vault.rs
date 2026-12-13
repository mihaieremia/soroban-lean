#![no_std]
use soroban_sdk::{contract, contractimpl, contracttype, token, Address, Env, Map};

#[contracttype]
#[derive(Clone)]
pub struct Position {
    pub amount: i128,
    pub epoch: u32,
}

#[contracttype]
pub enum Key {
    Records,
    Limit,
    Controller,
}

#[contract]
pub struct Vault;

fn commit(e: &Env, asset: Address, position: Position) {
    let store = e.storage().persistent();
    let mut records: Map<Address, Position> = store.get(&Key::Records).unwrap();
    records.set(asset, position);
    store.set(&Key::Records, &records);
}

fn load(e: &Env, asset: &Address) -> Position {
    let records: Map<Address, Position> = e.storage().persistent().get(&Key::Records).unwrap();
    records.get(asset.clone()).unwrap()
}

fn write_limit(e: &Env, n: u32) -> u32 {
    let store = e.storage().persistent();
    store.set(&Key::Limit, &n);
    n
}

fn forward(e: &Env, value: u32) -> u32 {
    write_limit(e, value)
}

#[contractimpl]
impl Vault {
    pub fn __constructor(e: Env, first: Address, second: Address, controller: Address) {
        e.storage().instance().set(&Key::Controller, &controller);
        let mut records = Map::new(&e);
        for asset in [first, second] {
            records.set(
                asset,
                Position {
                    amount: 0,
                    epoch: 0,
                },
            );
        }
        e.storage().persistent().set(&Key::Records, &records);
    }

    pub fn deposit(e: Env, asset: Address, who: Address, amount: i128) -> i128 {
        who.require_auth();
        assert!(amount > 0);
        let mut row = load(&e, &asset);
        row.amount = row.amount.checked_add(amount).unwrap();
        let result = row.amount;
        token::Client::new(&e, &asset).transfer(&who, &e.current_contract_address(), &amount);
        commit(&e, asset, row);
        result
    }

    pub fn withdraw(e: Env, asset: Address, amount: i128, to: Address) -> i128 {
        // A synthetic settlement requires the designated test controller.
        let controller: Address = e.storage().instance().get(&Key::Controller).unwrap();
        controller.require_auth();
        assert!(amount > 0);
        let mut row = load(&e, &asset);
        row.amount = row.amount.checked_sub(amount).unwrap();
        assert!(row.amount >= 0);
        let result = row.amount;
        commit(&e, asset.clone(), row);
        token::Client::new(&e, &asset).transfer(&e.current_contract_address(), &to, &amount);
        result
    }

    pub fn checkpoint(e: Env, asset: Address, epoch: u32) {
        let mut row = load(&e, &asset);
        row.epoch = epoch;
        commit(&e, asset, row);
    }

    pub fn set_limit(e: Env, limit: u32) -> u32 {
        forward(&e, limit)
    }
}
