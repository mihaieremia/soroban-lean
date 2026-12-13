#![no_std]
use soroban_sdk::{contract, contractimpl, symbol_short, vec, Address, Env, IntoVal};

#[contract]
pub struct Echo;

#[contractimpl]
impl Echo {
    pub fn accept(env: Env, n: u32) -> u32 {
        env.storage().instance().set(&4u32, &n);
        n
    }

    pub fn value(env: Env) -> u32 {
        env.storage().instance().get(&4u32).unwrap_or(0)
    }

    pub fn relay(env: Env, peer: Address, n: u32) -> u32 {
        env.invoke_contract(
            &peer,
            &symbol_short!("accept"),
            vec![&env, n.into_val(&env)],
        )
    }

    pub fn revert(env: Env, peer: Address, n: u32) {
        let _: u32 = env.invoke_contract(
            &peer,
            &symbol_short!("accept"),
            vec![&env, n.into_val(&env)],
        );
        panic!()
    }

    pub fn forward(env: Env, peer: Address, n: u32) -> u32 {
        env.invoke_contract(
            &peer,
            &symbol_short!("accept"),
            vec![&env, n.into_val(&env)],
        )
    }
}
