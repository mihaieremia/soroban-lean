#![no_std]
use soroban_sdk::{contract, contractimpl, Bytes, Env, Map, Vec};

#[contract]
pub struct Archive;

#[contractimpl]
impl Archive {
    pub fn count(_env: Env, pages: Vec<u32>) -> u32 {
        pages.len()
    }

    pub fn label(_env: Env, key: Bytes) -> bool {
        key.is_empty()
    }

    pub fn lookup(_env: Env, pages: Vec<u32>, at: u32) -> Option<u32> {
        pages.get(at)
    }

    pub fn bookmark(_env: Env, pages: Vec<u32>) -> Option<u32> {
        pages.first()
    }

    pub fn subjects(_env: Env, index: Map<u32, u32>) -> u32 {
        index.len()
    }
}
