#![no_std]

use soroban_sdk::{contract, contractimpl, Env};

#[contract]
pub struct FeeSplitContract;

#[contractimpl]
impl FeeSplitContract {
    /// Return the net amount and the charged fee. A requested fee above the
    /// available amount is capped, so the two parts always add up to `amount`.
    pub fn split(_env: Env, amount: u32, requested_fee: u32) -> (u32, u32) {
        let fee = if requested_fee > amount {
            amount
        } else {
            requested_fee
        };
        (amount - fee, fee)
    }
}

#[cfg(test)]
mod test {
    use super::*;

    #[test]
    fn endpoint_returns_conserved_split() {
        let env = Env::default();
        let id = env.register(FeeSplitContract, ());
        let client = FeeSplitContractClient::new(&env, &id);
        assert_eq!(client.split(&100, &20), (80, 20));
        assert_eq!(client.split(&100, &120), (0, 100));
        assert_eq!(client.split(&0, &5), (0, 0));
    }
}
