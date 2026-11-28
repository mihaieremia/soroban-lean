#![no_std]

use soroban_sdk::{contract, contractimpl, Env};

const PERSISTENT: u64 = 0;
const TEMPORARY: u64 = 1;
const INSTANCE: u64 = 2;

fn write(env: &Env, kind: u64, key: u64, value: u64) {
    match kind {
        PERSISTENT => env.storage().persistent().set(&key, &value),
        TEMPORARY => env.storage().temporary().set(&key, &value),
        INSTANCE => env.storage().instance().set(&key, &value),
        _ => panic!("invalid storage kind"),
    }
}

#[contract]
pub struct StorageLedger;

#[contractimpl]
impl StorageLedger {
    pub fn put(env: Env, kind: u64, key: u64, value: u64) -> u64 {
        write(&env, kind, key, value);
        value
    }

    pub fn get(env: Env, kind: u64, key: u64) -> u64 {
        let value = match kind {
            PERSISTENT => env.storage().persistent().get(&key),
            TEMPORARY => env.storage().temporary().get(&key),
            INSTANCE => env.storage().instance().get(&key),
            _ => panic!("invalid storage kind"),
        };
        value.unwrap_or(0)
    }

    pub fn has(env: Env, kind: u64, key: u64) -> u64 {
        let present = match kind {
            PERSISTENT => env.storage().persistent().has(&key),
            TEMPORARY => env.storage().temporary().has(&key),
            INSTANCE => env.storage().instance().has(&key),
            _ => panic!("invalid storage kind"),
        };
        u64::from(present)
    }

    pub fn remove(env: Env, kind: u64, key: u64) -> u64 {
        match kind {
            PERSISTENT => env.storage().persistent().remove(&key),
            TEMPORARY => env.storage().temporary().remove(&key),
            INSTANCE => env.storage().instance().remove(&key),
            _ => panic!("invalid storage kind"),
        }
        0
    }

    pub fn put_then_panic(env: Env, kind: u64, key: u64, value: u64) -> u64 {
        write(&env, kind, key, value);
        panic!("deliberate rollback fixture")
    }

    pub fn extend(env: Env, kind: u64, key: u64, threshold: u64, extend_to: u64) -> u64 {
        let threshold = u32::try_from(threshold).unwrap();
        let extend_to = u32::try_from(extend_to).unwrap();
        match kind {
            PERSISTENT => env
                .storage()
                .persistent()
                .extend_ttl(&key, threshold, extend_to),
            TEMPORARY => env
                .storage()
                .temporary()
                .extend_ttl(&key, threshold, extend_to),
            _ => panic!("expected a per-key TTL"),
        }
        0
    }

    pub fn extend_limited(
        env: Env,
        key: u64,
        extend_to: u64,
        min_extension: u64,
        max_extension: u64,
    ) -> u64 {
        env.storage().persistent().extend_ttl_with_limits(
            &key,
            u32::try_from(extend_to).unwrap(),
            u32::try_from(min_extension).unwrap(),
            u32::try_from(max_extension).unwrap(),
        );
        0
    }
}
