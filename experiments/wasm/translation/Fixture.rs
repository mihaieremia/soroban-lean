#![no_std]
use soroban_sdk::{contract, contractimpl, Env};
#[contract]
pub struct Quota;
#[contractimpl]
impl Quota {
    pub fn credit(_env: Env, a: u32, b: u32) -> u32 {
        a + b
    }
    pub fn debit(_env: Env, a: u32, b: u32) -> u32 {
        a - b
    }
    pub fn scale(_env: Env, a: u32, b: u32) -> u32 {
        a * b
    }
    pub fn quotient(_env: Env, a: u32, b: u32) -> u32 {
        a / b
    }
    pub fn remainder(_env: Env, a: u32, b: u32) -> u32 {
        a % b
    }
    pub fn shift_left(_env: Env, a: u32, b: u32) -> u32 {
        a << b
    }
    pub fn shift_right(_env: Env, a: u32, b: u32) -> u32 {
        a >> b
    }
    pub fn larger(_env: Env, a: u32, b: u32) -> u32 {
        if a < b {
            b
        } else {
            a
        }
    }
    pub fn merge(_env: Env, a: u32, b: u32) -> u32 {
        a | b
    }
    pub fn mask(_env: Env, a: u32, b: u32) -> u32 {
        a & b
    }
    pub fn toggle(_env: Env, a: u32, b: u32) -> u32 {
        a ^ b
    }
    pub fn allowed(_env: Env, demand: u32, limit: u32) -> u32 {
        if demand > limit {
            limit
        } else {
            demand
        }
    }
}
#[cfg(test)]
mod tests {
    #[test]
    fn bounded() {
        assert_eq!(super::Quota::allowed(soroban_sdk::Env::default(), 10, 4), 4);
    }
}
