#![no_std]
//! Synthetic eval fixture: shares redeemed against pooled assets.
use soroban_sdk::{contract, contractimpl, contracttype, Address, Env, Map};

#[contracttype]
enum DataKey { Shares, TotalShares, TotalAssets }

#[contract]
pub struct Vault;

#[contractimpl]
impl Vault {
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
        book.set(owner, held - shares);
        store.set(&DataKey::Shares, &book);
        store.set(&DataKey::TotalShares, &(total_shares - shares));
        store.set(&DataKey::TotalAssets, &(total_assets - assets));
        assets
    }
}
