#![no_std]

use soroban_sdk::{contract, contractimpl, vec, Address, Env, IntoVal, U256};

#[contract]
pub struct AuthorizedLedger;

#[contractimpl]
impl AuthorizedLedger {
    pub fn read(env: Env, key: u64) -> U256 {
        read_balance(&env, key)
    }

    pub fn credit(env: Env, owner: Address, key: u64, amount: U256) -> U256 {
        owner.require_auth();
        credit_balance(&env, key, &amount)
    }

    pub fn credit_projected(env: Env, owner: Address, key: u64, amount: U256) -> U256 {
        owner.require_auth_for_args(vec![&env, amount.into_val(&env)]);
        credit_balance(&env, key, &amount)
    }

    pub fn late_auth(env: Env, owner: Address, key: u64, amount: U256) -> U256 {
        env.storage().persistent().set(&key, &amount);
        owner.require_auth();
        amount
    }

    pub fn late_overflow(env: Env, owner: Address, key: u64, amount: U256) -> U256 {
        owner.require_auth();
        env.storage().persistent().set(&key, &amount);
        amount.add(&U256::from_u32(&env, 1))
    }
}

fn credit_balance(env: &Env, key: u64, amount: &U256) -> U256 {
    let balance = read_balance(env, key).checked_add(amount).unwrap();
    env.storage().persistent().set(&key, &balance);
    balance
}

fn read_balance(env: &Env, key: u64) -> U256 {
    env.storage()
        .persistent()
        .get(&key)
        .unwrap_or_else(|| U256::from_u32(env, 0))
}
