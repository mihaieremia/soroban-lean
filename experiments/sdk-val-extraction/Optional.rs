#![no_std]
use soroban_sdk::{contract, contractimpl};

#[contract]
pub struct Optional;

#[contractimpl]
impl Optional {
    pub fn flag(x: Option<bool>) -> Option<bool> { x }
    pub fn signed(x: Option<i32>) -> Option<i32> { x }
    pub fn count(x: Option<u32>) -> Option<u32> { x }
    pub fn wide(x: u64) -> u64 { x }
}
