#![no_std]
use soroban_sdk::{contract, contractimpl, Env};

#[contract]
pub struct Dispatch;

#[contractimpl]
impl Dispatch {
    pub fn free(_env: Env, loaded: u32, reserved: u32) -> u32 {
        loaded - reserved
    }

    pub fn paired(_env: Env, loaded: u32, reserved: u32) -> u32 {
        if loaded > reserved {
            loaded
        } else {
            reserved
        }
    }

    pub fn label(_env: Env, loaded: u32, reserved: u32) -> u32 {
        reserved * loaded
    }

    pub fn extra(_env: Env, loaded: u32, reserved: u32) -> u32 {
        loaded + reserved + 12
    }

    pub fn divide(_env: Env, loaded: u32, reserved: u32) -> u32 {
        let paired = if loaded < reserved { loaded } else { reserved };
        loaded - paired
    }
}
