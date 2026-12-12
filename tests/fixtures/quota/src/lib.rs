#![no_std]
use soroban_sdk::{contract, contractimpl, Env};
#[contract]
pub struct Quota;
#[contractimpl]
impl Quota {
    pub fn allowed(_env: Env, demand: u32, limit: u32) -> u32 {
        if demand > limit { limit } else { demand }
    }
}
#[cfg(test)]
mod tests {
    #[test]
    fn bounded() {
        assert_eq!(super::Quota::allowed(soroban_sdk::Env::default(), 10, 4), 4);
    }
}
