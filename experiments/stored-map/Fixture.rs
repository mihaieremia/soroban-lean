#![no_std]
use soroban_sdk::{contract, contractimpl, contracttype, Env, Map};

#[contracttype]
#[derive(Clone)]
pub struct Record {
    pub count: u32,
    pub live: bool,
}

#[contract]
pub struct Registry;

fn load(env: &Env) -> Map<u32, Record> {
    env.storage()
        .persistent()
        .get(&7u32)
        .unwrap_or(Map::new(env))
}

#[contractimpl]
impl Registry {
    pub fn edit(env: Env, key: u32, count: u32) -> Record {
        let mut records = load(&env);
        records.set(key, Record { count, live: true });
        let mut record = records.get(key).unwrap();
        record.live = false;
        records.set(key, record.clone());
        env.storage().persistent().set(&7u32, &records);
        record
    }

    pub fn erase(env: Env, key: u32) {
        let mut records = load(&env);
        records.remove(key);
        env.storage().persistent().set(&7u32, &records);
    }

    pub fn read(env: Env, key: u32) -> Option<Record> {
        load(&env).get(key)
    }

    pub fn reject(env: Env, key: u32, count: u32) {
        Self::edit(env.clone(), key, count);
        env.panic_with_error(soroban_sdk::Error::from_contract_error(9));
    }
}
