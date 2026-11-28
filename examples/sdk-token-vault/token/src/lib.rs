#![no_std]

use soroban_sdk::{contract, contractimpl, Address, Env};

#[contract]
pub struct Token;

#[contractimpl]
impl Token {
    pub fn transfer(env: Env, from: Address, to: Address, amount: u32) {
        from.require_auth();
        let balances = env.storage().persistent();
        let from_balance: u32 = balances.get(&from).unwrap_or(0);
        let new_from = from_balance.checked_sub(amount).unwrap();
        if from == to {
            return;
        }
        let to_balance: u32 = balances.get(&to).unwrap_or(0);
        let new_to = to_balance.checked_add(amount).unwrap();

        balances.set(&from, &new_from);
        balances.set(&to, &new_to);
    }
}
