#![no_std]
use soroban_sdk::{contract, contractimpl, Env};

#[contract]
pub struct Updates;

#[contractimpl]
impl Updates {
    pub fn initialize(env: Env) -> u32 {
        env.storage().persistent().update(&7u32, |_: Option<u32>| 8)
    }

    pub fn decline(env: Env) -> u32 {
        let p = env.storage().persistent();
        let reply: Result<u32, u32> = p.try_update(&7u32, |prior: Option<u32>| {
            p.set(&7u32, &43u32);
            Err(prior.unwrap())
        });
        reply.unwrap_err()
    }

    pub fn abort(env: Env) -> u32 {
        let p = env.storage().persistent();
        p.update(&7u32, |_: Option<u32>| {
            p.set(&7u32, &99u32);
            soroban_sdk::panic_with_error!(&env, soroban_sdk::Error::from_contract_error(17))
        })
    }

    pub fn increment(env: Env) -> u32 {
        env.storage()
            .persistent()
            .update(&7u32, |prior: Option<u32>| prior.unwrap() + 1)
    }

    pub fn exercise(env: Env) -> (u32, u32, u32, u32, u32, u32) {
        let p = env.storage().persistent();
        p.set(&7u32, &8u32);
        let value = p.update(&7u32, |old: Option<u32>| {
            p.set(&7u32, &21u32);
            p.set(&9u32, &32u32);
            old.unwrap() + 1
        });
        let saved: u32 = p.get(&7u32).unwrap();
        let other: u32 = p.get(&9u32).unwrap();
        let rejected: Result<u32, u32> = p.try_update(&7u32, |old: Option<u32>| {
            p.set(&7u32, &43u32);
            Err(old.unwrap())
        });
        assert_eq!(rejected, Err(9));
        let retained: u32 = p.get(&7u32).unwrap();
        let temporary = env
            .storage()
            .temporary()
            .update(&7u32, |old: Option<u32>| old.unwrap_or(0) + 2);
        let instance: Result<u32, u32> = env
            .storage()
            .instance()
            .try_update(&7u32, |old: Option<u32>| Ok(old.unwrap_or(0) + 3));
        (value, saved, other, retained, temporary, instance.unwrap())
    }
}

#[cfg(test)]
fn verify(env: &Env, contract: soroban_sdk::Address) {
    let client = UpdatesClient::new(env, &contract);
    let stored = || {
        env.as_contract(&contract, || {
            env.storage().persistent().get::<_, u32>(&7u32)
        })
    };
    assert_eq!(client.initialize(), 8);
    assert_eq!(stored(), Some(8));
    assert_eq!(client.decline(), 8);
    assert_eq!(stored(), Some(43));
    assert_eq!(
        client.try_abort(),
        Err(Ok(soroban_sdk::Error::from_contract_error(17)))
    );
    assert_eq!(stored(), Some(43));
    assert_eq!(client.increment(), 44);
    assert_eq!(stored(), Some(44));
    assert_eq!(client.exercise(), (9, 9, 32, 43, 2, 3));
    env.as_contract(&contract, || {
        let storage = env.storage();
        assert_eq!(storage.persistent().get(&7u32), Some(43u32));
        assert_eq!(storage.persistent().get(&9u32), Some(32u32));
        assert_eq!(storage.temporary().get(&7u32), Some(2u32));
        assert_eq!(storage.instance().get(&7u32), Some(3u32));
    });
}

#[cfg(test)]
#[test]
fn native_updates() {
    let env = Env::default();
    verify(&env, env.register(Updates, ()));
}

#[cfg(test)]
#[test]
fn guest_updates() {
    let env = Env::default();
    let guest: &[u8] = include_bytes!("../fixture.wasm");
    verify(&env, env.register(guest, ()));
}
