#![no_std]
use soroban_sdk::{contract, contractimpl, Env};

#[contract]
pub struct Payment;

#[contractimpl]
impl Payment {
    pub fn quote(_env: Env, amount: u32, rate: u32) -> (u32, u32) {
        if rate > 10000 {
            return (0, amount);
        }
        let product = (amount as u64) * (rate as u64);
        let charge = (product / 10000) as u32;
        (amount - charge, charge)
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn exact() {
        assert_eq!(
            super::Payment::quote(soroban_sdk::Env::default(), 100, 500),
            (95, 5)
        );
    }
}
