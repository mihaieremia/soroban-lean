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
    pub fn replace(env: Env, a: Address, x: Position, b: Address, y: Position) {
        let mut accounts: Map<Address, Position> = env.storage().persistent().get(&DataKey::Accounts).unwrap();
        accounts.set(a, x);
        accounts.set(b, y);
        env.storage().persistent().set(&DataKey::Accounts, &accounts);
    }

    pub fn read(env: Env, owner: Address) -> Option<Position> {
        let accounts: Map<Address, Position> = env.storage().persistent().get(&DataKey::Accounts)?;
        accounts.get(owner)
    }
}
