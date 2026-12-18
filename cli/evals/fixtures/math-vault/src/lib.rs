#![no_std]
//! Synthetic eval fixture: fixed-point arithmetic, widening mul-div, and narrowing cast safety.
use soroban_sdk::{contract, contractimpl, contracttype, token, Address, Env, I256, Map};

#[contracttype]
enum DataKey {
    Admin,
    Token,
    TotalAssets,
    TotalShares,
    RateU32,
    Shares,
}

#[contract]
pub struct MathVault;

#[contractimpl]
impl MathVault {
    /// Initialize vault admin and asset token once.
    pub fn __constructor(env: Env, admin: Address, asset: Address) {
        let store = env.storage().instance();
        store.set(&DataKey::Admin, &admin);
        store.set(&DataKey::Token, &asset);
    }

    /// Deposit `amount` assets from `from` and mint shares.
    pub fn deposit(env: Env, from: Address, amount: i128) -> i128 {
        from.require_auth();
        assert!(amount > 0);
        let shares = Self::convert_to_shares(env.clone(), amount);
        assert!(shares > 0);

        let asset: Address = env.storage().instance().get(&DataKey::Token).unwrap();
        let client = token::Client::new(&env, &asset);
        let this = env.current_contract_address();
        client.transfer(&from, &this, &amount);

        let store = env.storage().persistent();
        let total_assets: i128 = store.get(&DataKey::TotalAssets).unwrap_or(0);
        let total_shares: i128 = store.get(&DataKey::TotalShares).unwrap_or(0);
        let mut book: Map<Address, i128> = store.get(&DataKey::Shares).unwrap_or(Map::new(&env));
        let held = book.get(from.clone()).unwrap_or(0);
        book.set(from, held + shares);
        store.set(&DataKey::Shares, &book);
        store.set(&DataKey::TotalAssets, &(total_assets + amount));
        store.set(&DataKey::TotalShares, &(total_shares + shares));
        shares
    }

    /// Convert `assets` to shares rounding down via widened 256-bit arithmetic.
    pub fn convert_to_shares(env: Env, assets: i128) -> i128 {
        assert!(assets >= 0);
        let store = env.storage().persistent();
        let total_assets: i128 = store.get(&DataKey::TotalAssets).unwrap_or(0);
        let total_shares: i128 = store.get(&DataKey::TotalShares).unwrap_or(0);
        if total_shares == 0 || total_assets == 0 {
            assets
        } else {
            I256::from_i128(&env, assets)
                .mul(&I256::from_i128(&env, total_shares))
                .div(&I256::from_i128(&env, total_assets))
                .to_i128()
                .unwrap()
        }
    }

    /// Set a u32 rate from an i128 input. Administrator only.
    pub fn set_rate_u64(env: Env, rate: i128) -> u32 {
        let store = env.storage().instance();
        let admin: Address = store.get(&DataKey::Admin).unwrap();
        admin.require_auth();
        assert!(rate >= 0);
        #[cfg(not(feature = "bug-trunc-cast"))]
        let narrowed: u32 = rate.try_into().unwrap();
        #[cfg(feature = "bug-trunc-cast")]
        let narrowed: u32 = rate as u32;
        store.set(&DataKey::RateU32, &narrowed);
        narrowed
    }

    /// Multiply `amount * price / scale` without intermediate precision loss.
    pub fn mul_before_div(env: Env, amount: i128, price: i128, scale: i128) -> i128 {
        assert!(amount >= 0 && price >= 0 && scale > 0);
        #[cfg(not(feature = "bug-div-before-mul"))]
        let out = I256::from_i128(&env, amount)
            .mul(&I256::from_i128(&env, price))
            .div(&I256::from_i128(&env, scale))
            .to_i128()
            .unwrap();
        #[cfg(feature = "bug-div-before-mul")]
        let out = (amount / scale) * price;
        out
    }
}
