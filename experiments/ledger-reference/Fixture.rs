#![no_std]
use soroban_sdk::{contract, contractimpl, Env};

#[contract]
pub struct Deadlines;

#[contractimpl]
impl Deadlines {
    pub fn remaining(env: Env) -> u32 {
        env.storage().max_ttl()
    }
}
