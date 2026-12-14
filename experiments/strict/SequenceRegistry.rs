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
        store.set(&DataKey::TotalSupply, &42i128);
        store.set(&DataKey::Accounts, &accounts);
        store.set(&DataKey::Accounts, &accounts);
        env.storage().temporary().set(&DataKey::Accounts, &7i128);
        store.set(&DataKey::TotalSupply, &0i128);
    }

    pub fn read(env: Env, owner: Address) -> Option<Position> {
        let accounts: Map<Address, Position> = env.storage().persistent().get(&DataKey::Accounts)?;
        accounts.get(owner)
    }
}
