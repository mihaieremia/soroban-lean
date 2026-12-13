#![no_std]
use soroban_sdk::{contract, contractimpl, Address, Env};

#[contract]
pub struct Badges;

#[contractimpl]
impl Badges {
    pub fn assign(env: Env, owner: Address, number: u32) {
        owner.require_auth();
        env.storage().persistent().set(&owner, &number);
    }

    pub fn revoke(env: Env, owner: Address) {
        owner.require_auth();
        env.storage().persistent().remove(&owner);
    }

    pub fn lookup(env: Env, owner: Address) -> u32 {
        env.storage().persistent().get(&owner).unwrap_or(0)
    }

    pub fn exchange(env: Env, owner: Address, other: Address) {
        owner.require_auth();
        other.require_auth();
        let s = env.storage().persistent();
        let x: u32 = s.get(&owner).unwrap();
        let y: u32 = s.get(&other).unwrap();
        s.set(&owner, &y);
        s.set(&other, &x);
    }

    pub fn occupied(env: Env, owner: Address) -> bool {
        env.storage().persistent().has(&owner)
    }
}
