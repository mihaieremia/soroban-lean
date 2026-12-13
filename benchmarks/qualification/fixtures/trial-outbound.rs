#![no_std]
use soroban_sdk::{contract, contractimpl, Env};

#[contract]
pub struct Outbound;

#[contractimpl]
impl Outbound {
    pub fn headroom(_env: Env, actual: u32, floor: u32) -> u32 {
        if actual < floor {
            floor
        } else {
            actual
        }
    }

    pub fn outbound(_env: Env, west: u32, east: u32) -> u32 {
        if west > east {
            west
        } else {
            east
        }
    }
}
