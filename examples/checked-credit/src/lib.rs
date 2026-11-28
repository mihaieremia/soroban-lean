#![no_std]

use soroban_sdk::{contract, contractimpl};

pub fn credit_amount(balance: u64, amount: u64) -> u64 {
    balance + amount
}

#[contract]
pub struct Credit;

#[contractimpl]
impl Credit {
    pub fn credit(balance: u64, amount: u64) -> u64 {
        credit_amount(balance, amount)
    }
}
