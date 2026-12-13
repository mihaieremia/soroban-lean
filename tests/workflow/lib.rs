#![no_std]
use soroban_sdk::{contract, contractimpl, Env};
#[contract]
pub struct Cap;
#[contractimpl]
impl Cap {
    pub fn init(_env: Env, demand: u32) -> u32 {
        if demand > 100 { 100 } else { demand }
    }

    pub fn step(_env: Env, state: u32, limit: u32) -> u32 {
        if state > limit { limit } else { state }
    }
}
