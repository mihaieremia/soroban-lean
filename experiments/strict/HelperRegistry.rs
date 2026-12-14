#![no_std]
use soroban_sdk::{contract, contractimpl, contracttype, Address, Env, Map};

#[contracttype]
#[derive(Clone)]
pub struct Position {
    pub owner: Address,
    pub balance: i128,
    pub rewards: i128,
    pub updated_at: u64,
}

#[contracttype]
pub enum DataKey {
    Accounts,
    TotalSupply,
}

#[contract]
pub struct Registry;

#[contractimpl]
impl Registry {
    pub fn initialize(env: Env) {
        setup::initialize(&env);
    }

    pub fn read(env: Env, owner: Address) -> Option<Position> {
        query::read(&env, owner)
    }
}

mod setup {
    use super::*;
    pub(super) use inner::initialize;

    mod inner {
        use super::*;

        pub(crate) fn initialize(env: &Env) {
            let accounts: Map<Address, Position> = Map::new(env);
            let store = env.storage().persistent();
            Writes::accounts(&store, &accounts);
            supply(&store);
        }

        struct Writes;
        impl Writes {
            fn accounts(store: &soroban_sdk::storage::Persistent, accounts: &Map<Address, Position>) {
                save(store, &DataKey::Accounts, accounts);
            }
        }

        fn supply(store: &soroban_sdk::storage::Persistent) {
            save(store, &DataKey::TotalSupply, &zero());
        }

        fn save<T: soroban_sdk::IntoVal<Env, soroban_sdk::Val>>(
            store: &soroban_sdk::storage::Persistent,
            key: &DataKey,
            value: &T,
        ) {
            put(store, key, value);
        }

        fn put<T: soroban_sdk::IntoVal<Env, soroban_sdk::Val>>(
            store: &soroban_sdk::storage::Persistent,
            key: &DataKey,
            value: &T,
        ) {
            store.set(key, value);
        }

        fn zero() -> i128 {
            0
        }
    }
}

mod query {
    use super::*;

    pub(super) fn read(env: &Env, owner: Address) -> Option<Position> {
        let accounts = load(env)?;
        Lookup::find(&accounts, owner)
    }

    fn load(env: &Env) -> Option<Map<Address, Position>> {
        env.storage().persistent().get(&DataKey::Accounts)
    }

    struct Lookup;
    impl Lookup {
        fn find(accounts: &Map<Address, Position>, owner: Address) -> Option<Position> {
            accounts.get(owner)
        }
    }
}
