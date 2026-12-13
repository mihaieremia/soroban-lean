#![no_std]
use soroban_sdk::{contract, contractimpl, contracttype, Address, Env, Map};
#[contracttype]
#[derive(Clone)]
pub struct Position {
    pub balance: i128,
    pub epoch: u32,
}
#[contracttype]
#[derive(Clone)]
pub enum Key {
    Book,
    Current(Address),
}
#[contract]
pub struct Planner;
#[contractimpl]
impl Planner {
    pub fn put(env: Env, k: Address, v: Position) {
        env.storage().persistent().set(&k, &v);
    }
    pub fn get(env: Env, k: Address) -> Option<Position> {
        env.storage().persistent().get(&k)
    }
    pub fn del(env: Env, k: Address) {
        env.storage().persistent().remove(&k);
    }
    pub fn has(env: Env, k: Address) -> bool {
        env.storage().temporary().has(&k)
    }
    pub fn set_book(env: Env, k: Key, v: Map<Address, Position>) {
        env.storage().temporary().set(&k, &v);
    }
    pub fn get_book(env: Env, k: Key) -> Option<Map<Address, Position>> {
        env.storage().temporary().get(&k)
    }
    pub fn saves(env: Env, k: u32, v: u64) {
        env.storage().instance().set(&k, &v);
    }
    pub fn loads(env: Env, k: u32) -> Option<u64> {
        env.storage().instance().get(&k)
    }
}
