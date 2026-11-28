#![no_std]

use soroban_sdk::{
    contract, contracterror, contractimpl, map, symbol_short, vec, Bytes, Env, EnvBase, IntoVal,
    Val,
};

// Use the direct event API to exercise the host primitive with arbitrary topics.
#[allow(deprecated)]
fn emit(env: &Env, value: u64) {
    let nested = vec![env, value, value + 1];
    env.events()
        .publish((symbol_short!("first"), value), nested);
    env.events().publish(
        (symbol_short!("second"), true),
        map![env, (symbol_short!("total"), value)],
    );
}

#[contracterror]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(u32)]
pub enum FixtureError {
    Rejected = 17,
}

#[contract]
pub struct ContractEvents;

#[contractimpl]
#[allow(deprecated)]
impl ContractEvents {
    pub fn emit_pair(env: Env, value: u64) -> u64 {
        emit(&env, value);
        value
    }

    pub fn varied_topics(env: Env) {
        let nested = vec![&env, 11u32, 12u32];
        let map = map![&env, (symbol_short!("item"), 13u32)];
        let bytes = Bytes::from_array(&env, &[0x8f; 33]);
        let topics: soroban_sdk::Vec<Val> = vec![
            &env,
            symbol_short!("mixed").into_val(&env),
            nested.into_val(&env),
            map.into_val(&env),
            bytes.into_val(&env),
            false.into_val(&env),
        ];
        env.events().publish(topics, ());
        env.events().publish((), 14u32);
    }

    pub fn fail_after_emit(env: Env) -> Result<(), FixtureError> {
        emit(&env, 50);
        Err(FixtureError::Rejected)
    }

    pub fn trap_after_emit(env: Env) {
        emit(&env, 60);
        panic!();
    }

    pub fn no_events(value: u64) -> u64 {
        value
    }

    pub fn diagnostic(env: Env) {
        env.log_from_slice("diagnostic only", &[42u32.into_val(&env)])
            .unwrap();
    }

    pub fn emit_then_log(env: Env, value: u64) -> u64 {
        emit(&env, value);
        env.log_from_slice("after public events", &[value.into_val(&env)])
            .unwrap();
        value
    }
}
