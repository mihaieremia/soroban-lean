#![no_std]

use soroban_sdk::{
    contract, contracterror, contractimpl, symbol_short, vec, Address, Env, IntoVal, Symbol,
};

const TOTAL: Symbol = symbol_short!("TOTAL");

#[contracterror]
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
#[repr(u32)]
pub enum Error {
    AboveCap = 1,
}

#[contract]
pub struct Mirror;

#[contractimpl]
impl Mirror {
    pub fn total(env: Env) -> u32 {
        env.storage().instance().get(&TOTAL).unwrap_or(0)
    }

    pub fn sync(env: Env, meter: Address, delta: u32, cap: u32) -> Result<u32, Error> {
        let next: u32 = env.invoke_contract(
            &meter,
            &symbol_short!("add"),
            vec![&env, delta.into_val(&env)],
        );
        // Reject after Meter has written to its own instance storage.
        if next > cap {
            return Err(Error::AboveCap);
        }
        env.storage().instance().set(&TOTAL, &next);
        Ok(next)
    }
}
