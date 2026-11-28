#![no_std]

use soroban_sdk::{contract, contractimpl, Duration, Env, IntoVal, Timepoint, Val};

#[contract]
pub struct NumericAbi;

#[contractimpl]
impl NumericAbi {
    pub fn u_parts(hi: u64, lo: u64) -> u128 {
        (u128::from(hi) << 64) | u128::from(lo)
    }

    pub fn i_parts(hi: i64, lo: u64) -> i128 {
        (i128::from(hi) << 64) | i128::from(lo)
    }

    pub fn u_high(value: u128) -> u64 {
        (value >> 64) as u64
    }

    pub fn u_low(value: u128) -> u64 {
        value as u64
    }

    pub fn i_high(value: i128) -> i64 {
        (value >> 64) as i64
    }

    pub fn i_low(value: i128) -> u64 {
        value as u64
    }

    pub fn u_tag(env: Env, value: u128) -> u32 {
        let raw: Val = value.into_val(&env);
        raw.get_tag() as u32
    }

    pub fn i_tag(env: Env, value: i128) -> u32 {
        let raw: Val = value.into_val(&env);
        raw.get_tag() as u32
    }

    pub fn timepoint_from(env: Env, value: u64) -> Timepoint {
        Timepoint::from_unix(&env, value)
    }

    pub fn timepoint_into(value: Timepoint) -> u64 {
        value.to_unix()
    }

    pub fn timepoint_tag(env: Env, value: u64) -> u32 {
        Timepoint::from_unix(&env, value).to_val().get_tag() as u32
    }

    pub fn duration_from(env: Env, value: u64) -> Duration {
        Duration::from_seconds(&env, value)
    }

    pub fn duration_into(value: Duration) -> u64 {
        value.to_seconds()
    }

    pub fn duration_tag(env: Env, value: u64) -> u32 {
        Duration::from_seconds(&env, value).to_val().get_tag() as u32
    }
}
