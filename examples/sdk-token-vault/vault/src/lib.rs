#![no_std]

use soroban_sdk::{contract, contractimpl, symbol_short, Address, Env, Error, IntoVal, Val, Vec};

pub fn receipt_total(previous: u32, amount: u32) -> u32 {
    previous + amount
}

#[contract]
pub struct Vault;

#[contractimpl]
impl Vault {
    pub fn deposit(env: Env, token: Address, from: Address, amount: u32, abort: bool) -> Val {
        from.require_auth();
        let recipient = env.current_contract_address();
        let mut args = Vec::new(&env);
        args.push_back(from.into_val(&env));
        args.push_back(recipient.into_val(&env));
        args.push_back(amount.into_val(&env));
        env.invoke_contract::<()>(&token, &symbol_short!("transfer"), args);

        let receipts = env.storage().persistent();
        let old: u32 = receipts.get(&from).unwrap_or(0);
        receipts.set(&from, &receipt_total(old, amount));

        if abort {
            Error::from_contract_error(43).into_val(&env)
        } else {
            ().into_val(&env)
        }
    }
}
