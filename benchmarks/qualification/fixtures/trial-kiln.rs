#![no_std]
use soroban_sdk::{contract, contractimpl, Env};

#[contract]
pub struct Kiln;

#[contractimpl]
impl Kiln {
    pub fn floor(_env: Env, core: u32, skin: u32) -> u32 {
        if core > skin {
            core
        } else {
            skin
        }
    }

    pub fn gradient(_env: Env, core: u32, skin: u32) -> u32 {
        if core < skin {
            0
        } else {
            core - skin
        }
    }

    pub fn thermostat(_env: Env, core: u32, skin: u32) -> u32 {
        let low = if core < skin { core } else { skin };
        if low < 9 {
            9
        } else {
            low
        }
    }

    pub fn safety(_env: Env, core: u32, skin: u32) -> u32 {
        let high = if core > skin { core } else { skin };
        if high > 200 {
            200
        } else {
            high
        }
    }

    pub fn balance(_env: Env, core: u32, skin: u32) -> u32 {
        if core < skin {
            core + 12
        } else {
            skin + 12
        }
    }
}
