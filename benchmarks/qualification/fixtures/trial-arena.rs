#![no_std]
use soroban_sdk::{contract, contractimpl, Env};

#[contract]
pub struct Arena;

#[contractimpl]
impl Arena {
    pub fn admit(_env: Env, visitors: u32, seats: u32) -> u32 {
        if visitors < seats {
            visitors
        } else {
            seats
        }
    }

    pub fn standby(_env: Env, visitors: u32, seats: u32) -> u32 {
        if seats > visitors {
            0
        } else {
            visitors - seats
        }
    }

    pub fn spare(_env: Env, visitors: u32, seats: u32) -> u32 {
        if seats < visitors {
            visitors - seats
        } else {
            0
        }
    }

    pub fn ushers(_env: Env, visitors: u32, seats: u32) -> u32 {
        visitors + seats
    }

    pub fn capacity(_env: Env, visitors: u32, seats: u32) -> u32 {
        if seats > visitors {
            visitors
        } else {
            seats
        }
    }
}
