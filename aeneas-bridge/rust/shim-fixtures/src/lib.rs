//! Extraction fixtures: one module per shim addition. `scripts/check_shim_fixtures.py`
//! extracts this crate with the pinned Charon + Aeneas and checks that each fixture
//! function reaches the generated Lean and calls the expected shim external.
#![no_std]

/// Tuple `IntoVal<Env, Vec<Val>>` (arities 3, 6 and 8 are the ones downstream needs).
pub mod tuple_into_val {
    use soroban_sdk::{Address, Env, IntoVal, Symbol, Val, Vec};

    pub fn args3(env: &Env, a: &Address, b: u32, c: i128) -> Vec<Val> {
        (a.clone(), b, c).into_val(env)
    }

    pub fn args6(env: &Env, a: &Address, s: &Symbol, x: u32, y: u64, z: i128, w: bool) -> Vec<Val> {
        (a.clone(), s.clone(), x, y, z, w).into_val(env)
    }

    pub fn args8(env: &Env, a: &Address, b: &Address, x: u32, y: u32, z: i128, w: i128, p: bool, q: u64) -> Vec<Val> {
        (a.clone(), b.clone(), x, y, z, w, p, q).into_val(env)
    }
}

/// `soroban_sdk::auth` and `Env::authorize_as_current_contract`.
pub mod auth {
    use soroban_sdk::auth::{ContractContext, InvokerContractAuthEntry, SubContractInvocation};
    use soroban_sdk::{Address, Env, IntoVal, Symbol, Vec};

    pub fn authorize_transfer(env: &Env, token: &Address, to: &Address, amount: i128) {
        let mut entries = Vec::new(env);
        entries.push_back(InvokerContractAuthEntry::Contract(SubContractInvocation {
            context: ContractContext {
                contract: token.clone(),
                fn_name: Symbol::new(env, "transfer"),
                args: (env.current_contract_address(), to.clone(), amount).into_val(env),
            },
            sub_invocations: Vec::new(env),
        }));
        env.authorize_as_current_contract(entries);
    }
}

/// `#[contractclient]` client generation.
pub mod contractclient {
    use soroban_sdk::{contractclient, Address, Env};

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct PoolError {
        pub code: u32,
    }

    #[contractclient(name = "PoolClient")]
    pub trait Pool {
        fn supply(env: Env, from: Address, amount: i128) -> i128;
        fn withdraw(env: Env, to: Address, amount: i128) -> Result<i128, PoolError>;
        fn pause(env: Env);
    }

    pub fn supply_through_client(env: &Env, pool: &Address, from: &Address, amount: i128) -> i128 {
        PoolClient::new(env, pool).supply(from, &amount)
    }

    pub fn try_withdraw_through_client(env: &Env, pool: &Address, to: &Address, amount: i128) -> Option<i128> {
        match PoolClient::new(env, pool).try_withdraw(to, &amount) {
            Ok(Ok(v)) => Some(v),
            _ => None,
        }
    }

    pub fn pause_through_client(env: &Env, pool: &Address) {
        PoolClient::new(env, pool).pause()
    }
}

/// `StellarAssetClient::try_trust`.
pub mod try_trust {
    use soroban_sdk::token::StellarAssetClient;
    use soroban_sdk::{Address, Env};

    pub fn trust_ok(env: &Env, asset: &Address, holder: &Address) -> bool {
        matches!(StellarAssetClient::new(env, asset).try_trust(holder), Ok(Ok(())))
    }
}

/// `Map::get_unchecked`.
pub mod map_get_unchecked {
    use soroban_sdk::{Address, Map};

    pub fn balance_of(balances: &Map<Address, i128>, who: &Address) -> i128 {
        balances.get_unchecked(who.clone())
    }
}

/// `PartialEq` on `Executable`.
pub mod executable_eq {
    use soroban_sdk::{Address, Executable};

    pub fn is_stellar_asset(addr: &Address) -> bool {
        addr.executable() == Some(Executable::StellarAsset)
    }
}

pub mod map_env {
    use soroban_sdk::{Map, Vec};

    /// Builds a vector from a map's own environment, as stand-ins that only see the map do.
    pub fn values_vec(m: &Map<u32, i128>) -> Vec<i128> {
        let mut out = Vec::new(m.env());
        for (_, v) in m.iter() {
            out.push_back(v);
        }
        out
    }
}

pub mod bytes_copy_into_slice {
    use soroban_sdk::Bytes;

    /// Reads a 32-byte payload into a fixed array.
    pub fn to_array32(b: &Bytes) -> [u8; 32] {
        let mut out = [0u8; 32];
        b.copy_into_slice(&mut out);
        out
    }
}
