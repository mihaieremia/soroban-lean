#![no_std]
use soroban_sdk::{contract, contractimpl, contracttype, Address, Env};
#[contracttype]
pub enum DataKey { Position(Address), Pair(Address, u32) }
#[contracttype]
pub struct Position { pub balance: i128, pub updated_at: u64 }
#[contract]
pub struct Registry;
#[contractimpl]
impl Registry {
    pub fn position(env: Env, owner: Address) -> Option<Position> {
        env.storage().persistent().get(&DataKey::Position(owner))
    }
    pub fn exists(env: Env, id: u32, owner: Address) -> bool {
        env.storage().temporary().has(&DataKey::Pair(owner, id))
    }
    pub fn clear(env: Env, owner: Address, id: u32) {
        env.storage().instance().remove(&DataKey::Pair(owner, id))
    }
    pub fn save(env: Env, owner: Address, position: Position) {
        env.storage().persistent().set(&DataKey::Position(owner), &position)
    }
    pub fn replace(env: Env, position: Position, owner: Address) {
        env.storage().persistent().set(&DataKey::Position(owner), &position)
    }
    pub fn erase(env: Env, owner: Address) {
        env.storage().persistent().remove(&DataKey::Position(owner))
    }
}
