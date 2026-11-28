#![no_std]

use soroban_sdk::{contract, contractimpl, vec, Address, Env, IntoVal};

#[contract]
pub struct AuthGuard;

#[contractimpl]
impl AuthGuard {
    pub fn check(_env: Env, who: Address, value: u64) -> u64 {
        who.require_auth();
        value
    }

    pub fn check_twice(_env: Env, who: Address, value: u64) -> u64 {
        who.require_auth();
        who.require_auth();
        value
    }

    pub fn project(env: Env, who: Address, value: u64, _ignored: u64) -> u64 {
        who.require_auth_for_args(vec![&env, value.into_val(&env)]);
        value
    }
}
