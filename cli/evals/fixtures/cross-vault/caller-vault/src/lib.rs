#![no_std]
//! Caller vault invoking `PoolInterface` via `PoolClient`, `try_invoke_contract`, and `authorize_as_current_contract`.
use pool_iface::{PoolClient, PoolError};
use soroban_sdk::{
    auth::{ContractContext, InvokerContractAuthEntry, SubContractInvocation},
    contract, contractimpl, contracttype, Address, Env, IntoVal, Symbol, Vec,
};

#[contracttype]
enum VaultKey {
    Admin,
    Pool,
    Invested,
    FlashCount,
}

#[contract]
pub struct CallerVault;

#[contractimpl]
impl CallerVault {
    /// Initialize admin and trusted callee pool address once.
    pub fn initialize(env: Env, admin: Address, pool: Address) {
        admin.require_auth();
        let store = env.storage().instance();
        assert!(!store.has(&VaultKey::Admin));
        store.set(&VaultKey::Admin, &admin);
        store.set(&VaultKey::Pool, &pool);
        store.set(&VaultKey::Invested, &0i128);
        store.set(&VaultKey::FlashCount, &0u32);
    }

    /// Return total invested principal recorded by the vault.
    pub fn invested(env: Env) -> i128 {
        env.storage()
            .instance()
            .get(&VaultKey::Invested)
            .unwrap_or(0)
    }

    /// Return number of completed flash swaps.
    pub fn flash_count(env: Env) -> u32 {
        env.storage()
            .instance()
            .get(&VaultKey::FlashCount)
            .unwrap_or(0)
    }

    /// Deposit `amount` into the trusted pool via `try_invoke_contract` and record invested funds.
    pub fn invest(env: Env, amount: i128) -> i128 {
        let store = env.storage().instance();
        let admin: Address = store.get(&VaultKey::Admin).unwrap();
        admin.require_auth();
        assert!(amount > 0);
        let pool: Address = store.get(&VaultKey::Pool).unwrap();
        let this = env.current_contract_address();

        let mut entries = Vec::new(&env);
        entries.push_back(InvokerContractAuthEntry::Contract(SubContractInvocation {
            context: ContractContext {
                contract: pool.clone(),
                fn_name: Symbol::new(&env, "deposit"),
                args: (this.clone(), amount).into_val(&env),
            },
            sub_invocations: Vec::new(&env),
        }));
        env.authorize_as_current_contract(entries);

        let res = env.try_invoke_contract::<i128, PoolError>(
            &pool,
            &Symbol::new(&env, "deposit"),
            (this, amount).into_val(&env),
        );

        #[cfg(not(feature = "bug-unchecked-try"))]
        let deposited = match res {
            Ok(Ok(v)) => v,
            _ => panic!("pool deposit failed"),
        };
        #[cfg(feature = "bug-unchecked-try")]
        let deposited = {
            let _ = res;
            amount
        };

        let invested: i128 = store.get(&VaultKey::Invested).unwrap_or(0);
        store.set(&VaultKey::Invested, &(invested + deposited));
        deposited
    }

    /// Execute a flash loan against `pool`, authorizing this contract for the callee invocation.
    pub fn flash_swap(env: Env, pool: Address, amount: i128) -> i128 {
        assert!(amount > 0);
        let store = env.storage().instance();
        let stored_pool: Address = store.get(&VaultKey::Pool).unwrap();
        #[cfg(not(feature = "bug-unvalidated-callee"))]
        assert!(pool == stored_pool);
        #[cfg(feature = "bug-unvalidated-callee")]
        let _ = stored_pool;

        let this = env.current_contract_address();
        let mut entries = Vec::new(&env);
        entries.push_back(InvokerContractAuthEntry::Contract(SubContractInvocation {
            context: ContractContext {
                contract: pool.clone(),
                fn_name: Symbol::new(&env, "flash_loan"),
                args: (this.clone(), amount).into_val(&env),
            },
            sub_invocations: Vec::new(&env),
        }));
        env.authorize_as_current_contract(entries);

        let borrowed = PoolClient::new(&env, &pool).flash_loan(&this, &amount);
        let count: u32 = store.get(&VaultKey::FlashCount).unwrap_or(0);
        store.set(&VaultKey::FlashCount, &(count + 1));
        borrowed
    }
}
