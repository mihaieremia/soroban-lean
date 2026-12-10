#![no_std]

use soroban_sdk::{contract, contractimpl, symbol_short, Env, Symbol};

const LIMIT: Symbol = symbol_short!("LIMIT");

#[contract]
pub struct LimitContract;

#[contractimpl]
impl LimitContract {
    pub fn set_limit(env: Env, value: u32) {
        let mut env = env;
        set_limit_core(&mut env, value);
    }

    pub fn get_limit(env: Env) -> Option<u32> {
        get_limit_core(&env)
    }
}

pub fn set_limit_core(env: &mut Env, value: u32) {
    write_limit(env, value);
}

pub fn get_limit_core(env: &Env) -> Option<u32> {
    read_limit(env)
}

// In a real SDK build with all features enabled, the audit spelling forwards
// to the same persistent storage calls. The Aeneas shim has inherent methods
// of these names, so extraction sees an explicit mutable Env transition.
#[cfg(all(feature = "aeneas-audit", feature = "sdk-adapter"))]
#[allow(dead_code)]
trait AuditStorage {
    fn storage_persistent_set(&mut self, key: &Symbol, value: &u32);
    fn storage_persistent_get(&self, key: &Symbol) -> Option<u32>;
}

#[cfg(all(feature = "aeneas-audit", feature = "sdk-adapter"))]
impl AuditStorage for Env {
    fn storage_persistent_set(&mut self, key: &Symbol, value: &u32) {
        self.storage().persistent().set(key, value);
    }

    fn storage_persistent_get(&self, key: &Symbol) -> Option<u32> {
        self.storage().persistent().get(key)
    }
}

#[cfg(not(feature = "aeneas-audit"))]
fn write_limit(env: &mut Env, value: u32) {
    env.storage().persistent().set(&LIMIT, &value);
}

#[cfg(feature = "aeneas-audit")]
fn write_limit(env: &mut Env, value: u32) {
    env.storage_persistent_set(&LIMIT, &value);
}

#[cfg(not(feature = "aeneas-audit"))]
fn read_limit(env: &Env) -> Option<u32> {
    env.storage().persistent().get(&LIMIT)
}

#[cfg(feature = "aeneas-audit")]
fn read_limit(env: &Env) -> Option<u32> {
    env.storage_persistent_get(&LIMIT)
}

#[cfg(test)]
mod test {
    use super::*;

    #[test]
    fn two_calls_read_committed_limit() {
        let env = Env::default();
        let id = env.register(LimitContract, ());
        let client = LimitContractClient::new(&env, &id);
        assert_eq!(client.get_limit(), None);
        client.set_limit(&10);
        assert_eq!(client.get_limit(), Some(10));
        client.set_limit(&20);
        assert_eq!(client.get_limit(), Some(20));
    }
}
