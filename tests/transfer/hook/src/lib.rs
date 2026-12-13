#![no_std]

use soroban_sdk::{contract, contracterror, contractimpl, panic_with_error, symbol_short, Env};

#[contracterror]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u32)]
pub enum HookError {
    Rejected = 19,
}

#[contract]
pub struct Hook;

#[contractimpl]
impl Hook {
    pub fn __constructor(env: Env, allow: bool) {
        env.storage()
            .instance()
            .set(&symbol_short!("allow"), &allow);
    }

    pub fn check(env: Env) {
        let store = env.storage().persistent();
        let key = symbol_short!("count");
        let count: u32 = store.get(&key).unwrap_or(0);
        store.set(&key, &(count + 1));
        let allow: bool = env
            .storage()
            .instance()
            .get(&symbol_short!("allow"))
            .unwrap();
        if !allow {
            panic_with_error!(&env, HookError::Rejected);
        }
    }
}
