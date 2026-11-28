#![no_std]

use soroban_sdk::{contract, contractimpl, Address, Bytes, Env, String};

#[contract]
pub struct ContractIds;

fn asset_address(env: &Env, xdr: &[u8]) -> Address {
    env.deployer()
        .with_stellar_asset(Bytes::from_slice(env, xdr))
        .deployed_address()
}

#[contractimpl]
impl ContractIds {
    pub fn from_account(env: Env) -> Address {
        let strkey = String::from_str(
            &env,
            "GAAACAQDAQCQMBYIBEFAWDANBYHRAEISCMKBKFQXDAMRUGY4DUPB7JZX",
        );
        env.deployer()
            .with_address(Address::from_string(&strkey), [0; 32])
            .deployed_address()
    }

    pub fn from_contract(env: Env) -> Address {
        env.deployer()
            .with_current_contract(core::array::from_fn(|i| (255 - i) as u8))
            .deployed_address()
    }

    pub fn asset_native(env: Env) -> Address {
        asset_address(&env, &[0; 4])
    }

    pub fn asset_credit4(env: Env) -> Address {
        let mut xdr = [0; 44];
        xdr[3] = 1;
        xdr[4..8].copy_from_slice(b"USD\0");
        xdr[12..].fill(0x42);
        asset_address(&env, &xdr)
    }

    pub fn asset_credit12(env: Env) -> Address {
        let mut xdr = [0; 52];
        xdr[3] = 2;
        xdr[4..16].copy_from_slice(b"TWELVEASSET1");
        xdr[20..].copy_from_slice(&core::array::from_fn::<_, 32, _>(|i| (31 - i) as u8));
        asset_address(&env, &xdr)
    }

    pub fn asset_bad_arm(env: Env) -> Address {
        asset_address(&env, &[0, 0, 0, 3])
    }

    pub fn asset_bad_pubkey(env: Env) -> Address {
        let mut xdr = [0; 44];
        xdr[3] = 1;
        xdr[4..8].copy_from_slice(b"USD\0");
        xdr[11] = 1;
        asset_address(&env, &xdr)
    }

    pub fn asset_truncated(env: Env) -> Address {
        asset_address(&env, &[0, 0, 0, 2, b'A', b'B'])
    }

    pub fn asset_trailing(env: Env) -> Address {
        asset_address(&env, &[0, 0, 0, 0, 0])
    }
}
