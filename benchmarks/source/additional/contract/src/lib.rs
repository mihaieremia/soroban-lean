#![no_std]
use soroban_sdk::{contract, contractimpl, Env};

#[contract]
pub struct Ticket;

#[contractimpl]
impl Ticket {
    pub fn change_due(_env: Env, paid: u32, cost: u32) -> u32 {
        if paid < cost {
            0
        } else {
            paid - cost
        }
    }

    pub fn booking_total(_env: Env, seats: u32, fare: u32) -> u32 {
        seats * fare + 25
    }

    pub fn gross_limit(_env: Env, gross: u64, ceiling: u64) -> u64 {
        if gross > ceiling {
            ceiling
        } else {
            gross
        }
    }

    pub fn receivable(_env: Env, net: i64) -> i64 {
        if net < 0 {
            0
        } else {
            net
        }
    }

    pub fn reserve_amount(_env: Env, amount: u128, retained: u128) -> u128 {
        if amount < retained {
            amount
        } else {
            retained
        }
    }

    pub fn allocate(_env: Env, requested: u32, capacity: u32) -> u32 {
        if requested > capacity {
            capacity
        } else {
            requested
        }
    }
}
