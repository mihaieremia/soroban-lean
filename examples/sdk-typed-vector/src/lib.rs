#![no_std]

use soroban_sdk::{contract, contractimpl, Env, TryFromVal, Val, Vec};

#[contract]
pub struct TypedVector;

#[contractimpl]
impl TypedVector {
    pub fn pop_front(env: Env, input: Vec<Val>) -> (u32, u32, Vec<Val>) {
        let mut typed = Vec::<u32>::try_from_val(&env, &input.to_val()).unwrap();
        let (status, value) = pop_status(typed.try_pop_front().map_err(|_| ()));
        (status, value, typed.to_vals())
    }
}

pub fn pop_status(result: Result<Option<u32>, ()>) -> (u32, u32) {
    match result {
        Ok(None) => (0, 0),
        Ok(Some(value)) => (1, value),
        Err(()) => (2, 0),
    }
}
