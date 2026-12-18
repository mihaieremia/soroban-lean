#![no_std]
//! Synthetic eval fixture: endpoint signature argument validation (bounds, sign, address aliasing).
use soroban_sdk::{contract, contractimpl, contracttype, Address, Env, Map};

const MAX_FEE_BPS: u32 = 1_000;

#[contracttype]
enum DataKey {
    Admin,
    TokenA,
    TokenB,
    FeeBps,
    Balances,
}

#[contract]
pub struct ArgGuardVault;

#[contractimpl]
impl ArgGuardVault {
    /// Initialize admin and the two supported pool tokens once.
    pub fn initialize(env: Env, admin: Address, token_a: Address, token_b: Address) {
        admin.require_auth();
        assert!(token_a != token_b);
        let store = env.storage().instance();
        assert!(!store.has(&DataKey::Admin));
        store.set(&DataKey::Admin, &admin);
        store.set(&DataKey::TokenA, &token_a);
        store.set(&DataKey::TokenB, &token_b);
        store.set(&DataKey::FeeBps, &0u32);

        let mut balances: Map<Address, i128> = Map::new(&env);
        balances.set(admin, 100);
        balances.set(token_a, 10_000);
        balances.set(token_b, 10_000);
        env.storage().persistent().set(&DataKey::Balances, &balances);
    }

    /// Set swap fee in basis points (bounded to MAX_FEE_BPS). Administrator only.
    pub fn set_fee(env: Env, fee_bps: u32) {
        let store = env.storage().instance();
        let admin: Address = store.get(&DataKey::Admin).unwrap();
        admin.require_auth();
        #[cfg(not(feature = "bug-unbounded-fee"))]
        assert!(fee_bps <= MAX_FEE_BPS);
        #[cfg(feature = "bug-unbounded-fee")]
        let _ = fee_bps;
        store.set(&DataKey::FeeBps, &fee_bps);
    }

    /// Withdraw `amount` from `owner`'s balance and return the remaining balance.
    pub fn withdraw(env: Env, owner: Address, amount: i128) -> i128 {
        owner.require_auth();
        #[cfg(not(feature = "bug-zero-neg-amount"))]
        assert!(amount > 0);
        let store = env.storage().persistent();
        let mut balances: Map<Address, i128> = store.get(&DataKey::Balances).unwrap();
        let held = balances.get(owner.clone()).unwrap_or(0);
        assert!(held >= amount);
        let remaining = held - amount;
        balances.set(owner, remaining);
        store.set(&DataKey::Balances, &balances);
        remaining
    }

    /// Swap `amount_in` of `from_token` into `to_token` and return `amount_out`.
    pub fn swap_exact(
        env: Env,
        caller: Address,
        from_token: Address,
        to_token: Address,
        amount_in: i128,
    ) -> i128 {
        caller.require_auth();
        assert!(amount_in > 0);
        let inst = env.storage().instance();
        #[cfg(not(feature = "bug-aliased-addr"))]
        {
            assert!(from_token != to_token);
            let token_a: Address = inst.get(&DataKey::TokenA).unwrap();
            let token_b: Address = inst.get(&DataKey::TokenB).unwrap();
            assert!(
                (from_token == token_a && to_token == token_b)
                    || (from_token == token_b && to_token == token_a)
            );
        }
        let fee_bps: u32 = inst.get(&DataKey::FeeBps).unwrap_or(0);
        let fee = amount_in * (fee_bps as i128) / 10_000;
        let amount_out = amount_in - fee;

        let store = env.storage().persistent();
        let mut balances: Map<Address, i128> = store.get(&DataKey::Balances).unwrap();
        let from_bal = balances.get(from_token.clone()).unwrap_or(0);
        let to_bal = balances.get(to_token.clone()).unwrap_or(0);
        assert!(to_bal >= amount_out);
        balances.set(from_token, from_bal + amount_in);
        balances.set(to_token, to_bal - amount_out);
        store.set(&DataKey::Balances, &balances);
        amount_out
    }
}
