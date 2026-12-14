#![no_std]
//! Synthetic eval fixture: the vault lets an external strategy pull funds it invests.
use soroban_sdk::{contract, contractclient, contractimpl, contracttype, token, Address, Env};

#[contractclient(name = "StrategyClient")]
pub trait Strategy {
    fn pull(env: Env, from: Address, amount: i128);
}

#[contracttype]
enum DataKey { Admin, Token, Strategy, Invested }

#[contract]
pub struct Vault;

#[contractimpl]
impl Vault {
    /// Record the administrator, the vault token and the strategy once.
    pub fn initialize(env: Env, admin: Address, asset: Address, strategy: Address) {
        admin.require_auth();
        let store = env.storage().instance();
        assert!(!store.has(&DataKey::Admin));
        store.set(&DataKey::Admin, &admin);
        store.set(&DataKey::Token, &asset);
        store.set(&DataKey::Strategy, &strategy);
    }

    /// Let the strategy pull up to `amount` of the vault token and record what it pulled as invested.
    pub fn invest(env: Env, amount: i128) {
        let store = env.storage().instance();
        let admin: Address = store.get(&DataKey::Admin).unwrap();
        admin.require_auth();
        assert!(amount > 0);
        let asset: Address = store.get(&DataKey::Token).unwrap();
        let strategy: Address = store.get(&DataKey::Strategy).unwrap();
        let client = token::Client::new(&env, &asset);
        let this = env.current_contract_address();
        let expiry = env.ledger().sequence() + 1;
        let before = client.balance(&this);
        client.approve(&this, &strategy, &amount, &expiry);
        StrategyClient::new(&env, &strategy).pull(&this, &amount);
        client.approve(&this, &strategy, &0, &expiry);
        let pulled = before - client.balance(&this);
        let invested: i128 = store.get(&DataKey::Invested).unwrap_or(0);
        store.set(&DataKey::Invested, &(invested + pulled));
    }
}
