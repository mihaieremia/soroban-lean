#![no_std]
// Two persistent slots with different widths and independent updates.
use soroban_sdk::{contract, contractimpl, contracttype, Env};

#[contracttype]
enum Slot {
    Lower,
    Upper,
}

#[contract]
pub struct Bounds;

#[contractimpl]
impl Bounds {
    pub fn __constructor(env: Env) {
        let store = env.storage().persistent();
        store.set(&Slot::Lower, &10u32);
        store.set(&Slot::Upper, &20u64);
    }

    pub fn decrease(env: Env, amount: u32) -> (u32, u32) {
        let store = env.storage().persistent();
        let lower: u32 = store.get(&Slot::Lower).unwrap();
        let next = lower.checked_sub(amount).unwrap();
        store.set(&Slot::Lower, &next);
        (lower, next)
    }

    pub fn increase(env: Env, amount: u64) -> u64 {
        let store = env.storage().persistent();
        let upper: u64 = store.get(&Slot::Upper).unwrap();
        let next = upper.checked_add(amount).unwrap();
        store.set(&Slot::Upper, &next);
        next
    }
}
