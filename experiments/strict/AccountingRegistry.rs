#![no_std]
use soroban_sdk::{contract, contractimpl, contracttype, Address, Env, Map};

#[contracttype]
#[derive(Clone)]
pub struct Position {
    pub owner: Address,
    pub balance: i128,
    pub rewards: i128,
    pub updated_at: u64,
}

#[contracttype]
pub enum DataKey {
    Accounts,
    TotalSupply,
}

#[contract]
pub struct Registry;

#[contractimpl]
impl Registry {
    pub fn initialize(env: Env) {
        let accounts: Map<Address, Position> = Map::new(&env);
        let store = env.storage().persistent();
        store.set(&DataKey::Accounts, &accounts);
        store.set(&DataKey::TotalSupply, &0i128);
    }

    pub fn replace(env: Env, a: Address, x: Position, b: Address, y: Position) {
        let mut accounts = state::load(&env);
        state::apply(&mut accounts, a, x, b, y);
        state::save(&env, &accounts);
    }

    pub fn read(env: Env, owner: Address) -> Option<Position> {
        let accounts: Map<Address, Position> = env.storage().persistent().get(&DataKey::Accounts)?;
        accounts.get(owner)
    }
}

mod state {
    use super::*;

    pub fn load(env: &Env) -> Map<Address, Position> {
        env.storage().persistent().get(&DataKey::Accounts).unwrap()
    }

    pub fn apply(map: &mut Map<Address, Position>, a: Address, x: Position, b: Address, y: Position) {
        put(map, a, x);
        put(map, b, y);
    }

    fn put(map: &mut Map<Address, Position>, owner: Address, value: Position) {
        map.set(owner, value);
    }

    pub fn save(env: &Env, accounts: &Map<Address, Position>) {
        env.storage().persistent().set(&DataKey::Accounts, accounts);
    }
}
