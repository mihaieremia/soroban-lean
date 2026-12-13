#![no_std]
use soroban_sdk::{contract, contractimpl, Env};

#[contract]
pub struct Signal;

#[contractimpl]
impl Signal {
    pub fn band(_env: Env, pulse: u32, limit: u32) -> u32 {
        if pulse < limit {
            0
        } else if pulse == limit {
            1
        } else {
            2
        }
    }

    pub fn alarm(_env: Env, pulse: u32, limit: u32) -> u32 {
        if pulse > limit {
            1
        } else {
            0
        }
    }

    pub fn adjust(_env: Env, pulse: u32, limit: u32) -> u32 {
        if pulse < limit {
            pulse + 1
        } else {
            limit
        }
    }

    pub fn damp(_env: Env, pulse: u32, limit: u32) -> u32 {
        if pulse >= limit {
            pulse - limit
        } else {
            0
        }
    }

    pub fn silent(_env: Env, pulse: u32, limit: u32) -> u32 {
        if pulse == 0 && limit == 0 {
            0
        } else {
            1
        }
    }
}
