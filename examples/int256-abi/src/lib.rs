#![no_std]

use soroban_sdk::{contract, contractimpl, Bytes, Env, I256, U256};

#[contract]
pub struct Int256Abi;

#[contractimpl]
impl Int256Abi {
    pub fn u_parts(env: Env, hi_hi: u64, hi_lo: u64, lo_hi: u64, lo_lo: u64, limb: u64) -> u64 {
        let value = U256::from_parts(&env, hi_hi, hi_lo, lo_hi, lo_lo);
        read_limb(&value.to_be_bytes(), limb)
    }

    pub fn i_parts(env: Env, hi_hi: i64, hi_lo: u64, lo_hi: u64, lo_lo: u64, limb: u64) -> i64 {
        let value = I256::from_parts(&env, hi_hi, hi_lo, lo_hi, lo_lo);
        read_limb(&value.to_be_bytes(), limb) as i64
    }

    pub fn u_narrow(env: Env, lo_hi: u64, lo_lo: u64, limb: u64) -> u64 {
        let value = U256::from_parts(&env, 0, 0, lo_hi, lo_lo);
        read_low_limb(value.to_u128().unwrap(), limb)
    }

    pub fn i_narrow(env: Env, lo_hi: u64, lo_lo: u64, limb: u64) -> i64 {
        let extension = (lo_hi as i64) >> 63;
        let value = I256::from_parts(&env, extension, extension as u64, lo_hi, lo_lo);
        read_low_limb(value.to_i128().unwrap() as u128, limb) as i64
    }

    pub fn u_bytes(env: Env, bytes: Bytes, limb: u64) -> u64 {
        let value = U256::from_be_bytes(&env, &bytes);
        read_limb(&value.to_be_bytes(), limb)
    }

    pub fn i_bytes(env: Env, bytes: Bytes, limb: u64) -> i64 {
        let value = I256::from_be_bytes(&env, &bytes);
        read_limb(&value.to_be_bytes(), limb) as i64
    }

    pub fn u_bytes_tag(env: Env, bytes: Bytes) -> u64 {
        U256::from_be_bytes(&env, &bytes).to_val().get_tag() as u64
    }

    pub fn i_bytes_tag(env: Env, bytes: Bytes) -> u64 {
        I256::from_be_bytes(&env, &bytes).to_val().get_tag() as u64
    }

    pub fn byte_len(bytes: Bytes) -> u32 {
        bytes.len()
    }

    pub fn u_identity(value: U256) -> U256 {
        value
    }

    pub fn i_identity(value: I256) -> I256 {
        value
    }

    pub fn u_add(lhs: U256, rhs: U256) -> U256 {
        lhs.add(&rhs)
    }

    pub fn i_add(lhs: I256, rhs: I256) -> I256 {
        lhs.add(&rhs)
    }

    pub fn u_sub(lhs: U256, rhs: U256) -> U256 {
        lhs.sub(&rhs)
    }

    pub fn i_sub(lhs: I256, rhs: I256) -> I256 {
        lhs.sub(&rhs)
    }

    pub fn u_mul(lhs: U256, rhs: U256) -> U256 {
        lhs.mul(&rhs)
    }

    pub fn i_mul(lhs: I256, rhs: I256) -> I256 {
        lhs.mul(&rhs)
    }

    pub fn u_div(lhs: U256, rhs: U256) -> U256 {
        lhs.div(&rhs)
    }

    pub fn i_div(lhs: I256, rhs: I256) -> I256 {
        lhs.div(&rhs)
    }

    pub fn u_rem_euclid(lhs: U256, rhs: U256) -> U256 {
        lhs.rem_euclid(&rhs)
    }

    pub fn i_rem_euclid(lhs: I256, rhs: I256) -> I256 {
        lhs.rem_euclid(&rhs)
    }

    pub fn u_pow(base: U256, exponent: u32) -> U256 {
        base.pow(exponent)
    }

    pub fn i_pow(base: I256, exponent: u32) -> I256 {
        base.pow(exponent)
    }

    pub fn u_shl(value: U256, bits: u32) -> U256 {
        value.shl(bits)
    }

    pub fn i_shl(value: I256, bits: u32) -> I256 {
        value.shl(bits)
    }

    pub fn u_shr(value: U256, bits: u32) -> U256 {
        value.shr(bits)
    }

    pub fn i_shr(value: I256, bits: u32) -> I256 {
        value.shr(bits)
    }

    pub fn u_checked_add(lhs: U256, rhs: U256) -> Option<U256> {
        lhs.checked_add(&rhs)
    }

    pub fn i_checked_add(lhs: I256, rhs: I256) -> Option<I256> {
        lhs.checked_add(&rhs)
    }

    pub fn u_checked_sub(lhs: U256, rhs: U256) -> Option<U256> {
        lhs.checked_sub(&rhs)
    }

    pub fn i_checked_sub(lhs: I256, rhs: I256) -> Option<I256> {
        lhs.checked_sub(&rhs)
    }

    pub fn u_checked_mul(lhs: U256, rhs: U256) -> Option<U256> {
        lhs.checked_mul(&rhs)
    }

    pub fn i_checked_mul(lhs: I256, rhs: I256) -> Option<I256> {
        lhs.checked_mul(&rhs)
    }

    pub fn u_checked_pow(base: U256, exponent: u32) -> Option<U256> {
        base.checked_pow(exponent)
    }

    pub fn i_checked_pow(base: I256, exponent: u32) -> Option<I256> {
        base.checked_pow(exponent)
    }
}

fn read_limb(bytes: &Bytes, limb: u64) -> u64 {
    assert!(limb < 4);
    let start = (limb as u32) * 8;
    let mut value = 0;
    for offset in 0..8 {
        value = (value << 8) | u64::from(bytes.get_unchecked(start + offset));
    }
    value
}

fn read_low_limb(value: u128, limb: u64) -> u64 {
    match limb {
        2 => (value >> 64) as u64,
        3 => value as u64,
        _ => panic!("limb must be 2 or 3"),
    }
}
