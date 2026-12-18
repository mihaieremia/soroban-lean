#![no_std]
//! Callee lending pool implementing `PoolInterface`.
use pool_iface::PoolError;
use soroban_sdk::{contract, contractimpl, contracttype, Address, Env, Map};

#[contracttype]
enum PoolKey {
    Admin,
    Paused,
    Liquidity,
    Deposits,
}

#[contract]
pub struct CalleePool;

#[contractimpl]
impl CalleePool {
    /// Initialize pool admin and initial liquidity.
    pub fn initialize(env: Env, admin: Address, initial_liquidity: i128) {
        admin.require_auth();
        assert!(initial_liquidity >= 0);
        let store = env.storage().instance();
        assert!(!store.has(&PoolKey::Admin));
        store.set(&PoolKey::Admin, &admin);
        store.set(&PoolKey::Paused, &false);
        store.set(&PoolKey::Liquidity, &initial_liquidity);
    }

    /// Pause or unpause pool operations. Administrator only.
    pub fn set_paused(env: Env, paused: bool) {
        let store = env.storage().instance();
        let admin: Address = store.get(&PoolKey::Admin).unwrap();
        admin.require_auth();
        store.set(&PoolKey::Paused, &paused);
    }

    /// Return current pool liquidity.
    pub fn liquidity(env: Env) -> i128 {
        env.storage()
            .instance()
            .get(&PoolKey::Liquidity)
            .unwrap_or(0)
    }

    /// Record a deposit from `from`; fails with `PoolError::Paused` when paused.
    pub fn deposit(env: Env, from: Address, amount: i128) -> Result<i128, PoolError> {
        from.require_auth();
        let inst = env.storage().instance();
        let paused: bool = inst.get(&PoolKey::Paused).unwrap_or(false);
        if paused {
            return Err(PoolError::Paused);
        }
        if amount <= 0 {
            return Err(PoolError::InsufficientLiquidity);
        }
        let liq: i128 = inst.get(&PoolKey::Liquidity).unwrap_or(0);
        inst.set(&PoolKey::Liquidity, &(liq + amount));

        let store = env.storage().persistent();
        let mut deposits: Map<Address, i128> = store.get(&PoolKey::Deposits).unwrap_or(Map::new(&env));
        let prev = deposits.get(from.clone()).unwrap_or(0);
        deposits.set(from, prev + amount);
        store.set(&PoolKey::Deposits, &deposits);
        Ok(amount)
    }

    /// Execute a flash loan to `receiver` if pool is active and liquid.
    pub fn flash_loan(env: Env, receiver: Address, amount: i128) -> Result<i128, PoolError> {
        receiver.require_auth();
        let inst = env.storage().instance();
        let paused: bool = inst.get(&PoolKey::Paused).unwrap_or(false);
        if paused {
            return Err(PoolError::Paused);
        }
        let liq: i128 = inst.get(&PoolKey::Liquidity).unwrap_or(0);
        if amount <= 0 || amount > liq {
            return Err(PoolError::InsufficientLiquidity);
        }
        Ok(amount)
    }
}
