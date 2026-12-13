#![no_std]
use soroban_sdk::{contract, contractimpl, Env};

#[contract]
pub struct Market;

#[contractimpl]
impl Market {
    pub fn cap_order(_env: Env, requested: u32, available: u32) -> u32 {
        if requested > available {
            available
        } else {
            requested
        }
    }

    pub fn reserve_floor(_env: Env, reserve: u32, minimum: u32) -> u32 {
        if reserve < minimum {
            minimum
        } else {
            reserve
        }
    }

    pub fn combine_lots(_env: Env, settled: u32, pending: u32) -> u32 {
        settled + pending
    }

    pub fn spend_credit(_env: Env, balance: u32, cost: u32) -> u32 {
        balance - cost
    }

    pub fn quote_order(_env: Env, units: u32, price: u32) -> u32 {
        units * price
    }

    pub fn deviation(_env: Env, price: u32, target: u32) -> u32 {
        if price < target {
            target - price
        } else {
            price - target
        }
    }

    pub fn service_fee(_env: Env, amount: u32, rate: u32) -> (u32, u32) {
        if rate > 10000 {
            return (0, amount);
        }
        let product = (amount as u64) * (rate as u64);
        let charge = (product / 10000) as u32;
        (amount - charge, charge)
    }

    pub fn network_fee(_env: Env, amount: u32, rate: u32) -> (u32, u32) {
        if rate > 10000 {
            return (0, amount);
        }
        let product = (amount as u64) * (rate as u64);
        let charge = ((product + 9999) / 10000) as u32;
        (amount - charge, charge)
    }
}
