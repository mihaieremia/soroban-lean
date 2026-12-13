#![no_std]
use soroban_sdk::{contract, contractimpl, Env};
#[contract]
pub struct Payment;
#[contractimpl]
impl Payment {
    pub fn total(_env: Env, left: u32, right: u32) -> u32 { left + right }
    pub fn cost(_env: Env, price: u32, units: u32) -> u32 { price * units }
    pub fn spend(_env: Env, balance: u32, cost: u32) -> u32 { balance - cost }
    pub fn quote(_env: Env, amount: u32, rate: u32) -> (u32, u32) {
        if rate > 10000 { return (0, amount); }
        let product = (amount as u64) * (rate as u64);
        let charge = ((product + 9999) / 10000) as u32;
        (amount - charge, charge)
    }
}
