#![no_std]
use soroban_sdk::{contract, contractimpl, Env};

#[contract]
pub struct Inbound;

#[contractimpl]
impl Inbound {
    pub fn moor(_env: Env, ships: u32, berths: u32) -> u32 {
        if ships > berths {
            berths
        } else {
            ships
        }
    }

    pub fn offload(_env: Env, crates: u32, each: u32) -> u32 {
        crates * each
    }

    pub fn inbound(_env: Env, west: u32, east: u32) -> u32 {
        west + east
    }
}
