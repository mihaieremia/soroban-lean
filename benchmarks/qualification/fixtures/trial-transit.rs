#![no_std]
use soroban_sdk::{contract, contractimpl, Env};

#[contract]
pub struct Transit;

#[contractimpl]
impl Transit {
    pub fn lag(_env: Env, elapsed: u32, cutoff: u32) -> u32 {
        if elapsed > cutoff {
            elapsed - cutoff
        } else {
            cutoff - elapsed
        }
    }

    pub fn early(_env: Env, elapsed: u32, cutoff: u32) -> u32 {
        if elapsed <= cutoff {
            1
        } else {
            0
        }
    }

    pub fn same(_env: Env, elapsed: u32, cutoff: u32) -> u32 {
        if elapsed == cutoff {
            1
        } else {
            0
        }
    }

    pub fn zone(_env: Env, elapsed: u32, cutoff: u32) -> u32 {
        if elapsed <= cutoff {
            2
        } else {
            8
        }
    }

    pub fn lateness(_env: Env, elapsed: u32, cutoff: u32) -> u32 {
        if elapsed >= cutoff {
            cutoff
        } else {
            0
        }
    }
}
