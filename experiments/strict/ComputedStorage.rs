#![no_std]
use soroban_sdk::{contract, contractimpl, contracttype, Address, Env};

#[contracttype]
pub enum DataKey { Position(Address) }
#[contracttype]
pub struct Position { pub balance: i128, pub updated_at: u64 }

#[contract]
pub struct Registry;
#[contractimpl]
impl Registry {
    pub fn position(env: Env, owner: Address) -> Option<Position> {
        env.storage().persistent().get(&DataKey::Position(owner))
    }
    pub fn reset(env: Env, owner: Address) {
        let row = Position { balance: 0, updated_at: 0 };
        env.storage().persistent().set(&DataKey::Position(owner), &row)
    }
    pub fn deposit(env: Env, at: u32, owner: Address, amount: u64) {
        let row = Position { updated_at: at as u64, balance: (amount as i128) * (at as i128) };
        env.storage().persistent().set(&DataKey::Position(owner), &row)
    }
}
