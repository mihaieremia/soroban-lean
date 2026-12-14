#![no_std]
//! Synthetic eval fixture: shares redeemed against pooled assets.
use soroban_sdk::{contract, contractimpl, contracttype, token, Address, Env, Map};

#[contracttype]
enum DataKey { Token, Shares, TotalShares, TotalAssets }

#[contract]
pub struct Vault;

#[contractimpl]
impl Vault {
    /// Record the token whose assets back the shares.
    pub fn __constructor(env: Env, asset: Address) {
        env.storage().instance().set(&DataKey::Token, &asset);
    }

    /// Burn `shares` held by `owner` and return the assets released to the owner.
    pub fn redeem(env: Env, owner: Address, shares: i128) -> i128 {
        owner.require_auth();
        assert!(shares > 0);
        let store = env.storage().persistent();
        let total_shares: i128 = store.get(&DataKey::TotalShares).unwrap_or(0);
        let total_assets: i128 = store.get(&DataKey::TotalAssets).unwrap_or(0);
        let mut book: Map<Address, i128> = store.get(&DataKey::Shares).unwrap();
        let held = book.get(owner.clone()).unwrap_or(0);
        assert!(held >= shares && total_shares > 0);
        let assets = shares * total_assets / total_shares;
        book.set(owner.clone(), held - shares);
        store.set(&DataKey::Shares, &book);
        store.set(&DataKey::TotalShares, &(total_shares - shares));
        store.set(&DataKey::TotalAssets, &(total_assets - assets));
        let asset: Address = env.storage().instance().get(&DataKey::Token).unwrap();
        token::Client::new(&env, &asset).transfer(&env.current_contract_address(), &owner, &assets);
        assets
    }
}
