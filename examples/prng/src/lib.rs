#![no_std]

use soroban_sdk::{contract, contractimpl, Bytes, Env, Val, Vec};

#[contract]
pub struct PrngFixture;

#[contractimpl]
impl PrngFixture {
    pub fn draw_bytes(env: Env, length: u32) -> Bytes {
        env.prng().gen_len(length)
    }

    pub fn reseed(env: Env, seed: Bytes, length: u32) -> Bytes {
        let prng = env.prng();
        prng.seed(seed);
        prng.gen_len(length)
    }

    pub fn reset(env: Env, seed: Bytes) -> (Bytes, Bytes) {
        let prng = env.prng();
        prng.seed(seed.clone());
        let first: Bytes = prng.gen_len(65u32);
        prng.seed(seed);
        (first, prng.gen_len(65u32))
    }

    pub fn mixed(env: Env) -> (Bytes, Bytes, u64, Bytes, u64) {
        let prng = env.prng();
        (
            prng.gen_len(1u32),
            prng.gen_len(0u32),
            prng.gen(),
            prng.gen_len(53u32),
            prng.gen(),
        )
    }

    pub fn range(env: Env, low: u64, high: u64) -> u64 {
        env.prng().gen_range(low..=high)
    }

    pub fn range_then_word(env: Env, low: u64, high: u64) -> (u64, u64) {
        let prng = env.prng();
        (prng.gen_range(low..=high), prng.gen())
    }

    pub fn shuffle(env: Env, input: Vec<Val>) -> (Vec<Val>, Vec<Val>, u64) {
        let prng = env.prng();
        let mut permuted = input.clone();
        prng.shuffle(&mut permuted);
        (input, permuted, prng.gen())
    }
}
