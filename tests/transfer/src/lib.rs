#![no_std]

use soroban_sdk::{contract, contractimpl, symbol_short, vec, Address, Env};

#[contract]
pub struct Transfer;

#[contractimpl]
impl Transfer {
    pub fn __constructor(env: Env, first: Address, second: Address, third: Address) {
        assert!(first != second && first != third && second != third);
        let balances = env.storage().persistent();
        balances.set(&first, &100u64);
        balances.set(&second, &20u64);
        balances.set(&third, &45u64);
    }

    pub fn transfer(env: Env, from: Address, to: Address, amount: u64, hook: Address) {
        from.require_auth();
        assert!(from != to);
        let balances = env.storage().persistent();
        let debit: u64 = balances.get(&from).unwrap_or(0);
        let credit: u64 = balances.get(&to).unwrap_or(0);
        let next_debit = debit.checked_sub(amount).unwrap();
        let next_credit = credit.checked_add(amount).unwrap();
        balances.set(&from, &next_debit);
        balances.set(&to, &next_credit);
        env.invoke_contract::<()>(&hook, &symbol_short!("check"), vec![&env]);
    }
}
