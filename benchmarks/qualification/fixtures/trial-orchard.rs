#![no_std]
use soroban_sdk::{contract, contractimpl, Env};

#[contract]
pub struct Orchard;

#[contractimpl]
impl Orchard {
    pub fn pick(_env: Env, trees: u32, yield_each: u32) -> u32 {
        trees * yield_each
    }

    pub fn crates(_env: Env, trees: u32, yield_each: u32) -> u32 {
        6 + trees * yield_each
    }

    pub fn trays(_env: Env, trees: u32, yield_each: u32) -> u32 {
        trees * 2 + yield_each
    }

    pub fn gift(_env: Env, trees: u32, yield_each: u32) -> u32 {
        trees * yield_each
    }

    pub fn waste(_env: Env, trees: u32, yield_each: u32) -> u32 {
        if trees == 0 {
            0
        } else {
            trees * yield_each - 1
        }
    }
}
