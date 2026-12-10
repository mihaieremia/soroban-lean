#![no_std]

use soroban_sdk::{contract, contractimpl, symbol_short, Address, Env, Symbol};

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

    pub fn announce_limit(env: Env, author: Address, value: u32) {
        let mut env = env;
        announce_limit_core(&mut env, &author, value);
    }
}

pub fn set_limit_core(env: &mut Env, value: u32) {
    write_limit(env, value);
}

pub fn get_limit_core(env: &Env) -> Option<u32> {
    read_limit(env)
}

pub fn announce_limit_core(env: &mut Env, author: &Address, value: u32) {
    authorize_announcement(env, author);
    publish_announcement(env, value);
}

#[cfg(not(feature = "aeneas-audit"))]
fn authorize_announcement(_env: &mut Env, author: &Address) {
    author.require_auth();
}

#[cfg(feature = "aeneas-audit")]
fn authorize_announcement(env: &mut Env, author: &Address) {
    env.require_auth(author);
}

#[cfg(not(feature = "aeneas-audit"))]
#[allow(deprecated)]
fn publish_announcement(env: &mut Env, value: u32) {
    env.events().publish((LIMIT,), value);
}

#[cfg(feature = "aeneas-audit")]
fn publish_announcement(env: &mut Env, value: u32) {
    env.publish_u32_event(&LIMIT, value);
}

// With all features enabled, these methods forward to the real SDK.
// The Aeneas shim provides the same methods as mutable Env operations,
// so extraction threads the host state through each effect.
#[cfg(all(feature = "aeneas-audit", feature = "sdk-adapter"))]
#[allow(dead_code)]
trait AuditEnv {
    fn storage_persistent_set(&mut self, key: &Symbol, value: &u32);
    fn storage_persistent_get(&self, key: &Symbol) -> Option<u32>;
    fn require_auth(&mut self, author: &Address);
    fn publish_u32_event(&mut self, topic: &Symbol, value: u32);
}

#[cfg(all(feature = "aeneas-audit", feature = "sdk-adapter"))]
impl AuditEnv for Env {
    fn storage_persistent_set(&mut self, key: &Symbol, value: &u32) {
        self.storage().persistent().set(key, value);
    }

    fn storage_persistent_get(&self, key: &Symbol) -> Option<u32> {
        self.storage().persistent().get(key)
    }

    fn require_auth(&mut self, author: &Address) {
        author.require_auth();
    }

    #[allow(deprecated)]
    fn publish_u32_event(&mut self, topic: &Symbol, value: u32) {
        self.events().publish((topic.clone(),), value);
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
    use soroban_sdk::{
        testutils::{Address as _, Events as _},
        vec, IntoVal,
    };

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

    #[test]
    fn announcement_requires_auth_and_emits_the_value() {
        let env = Env::default();
        let id = env.register(LimitContract, ());
        let client = LimitContractClient::new(&env, &id);
        let author = Address::generate(&env);
        assert!(client.try_announce_limit(&author, &10).is_err());
        assert!(env.events().all().events().is_empty());

        env.mock_all_auths();
        client.announce_limit(&author, &10);
        assert_eq!(
            env.events().all(),
            vec![
                &env,
                (id, vec![&env, LIMIT.into_val(&env)], 10u32.into_val(&env))
            ]
        );
    }
}
