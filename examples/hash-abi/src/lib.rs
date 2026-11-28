#![no_std]

use soroban_sdk::{contract, contractimpl, Bytes, BytesN, Env};

#[contract]
pub struct HashAbi;

#[contractimpl]
impl HashAbi {
    pub fn sha256(env: Env, bytes: Bytes) -> BytesN<32> {
        env.crypto().sha256(&bytes).to_bytes()
    }

    pub fn keccak256(env: Env, bytes: Bytes) -> BytesN<32> {
        env.crypto().keccak256(&bytes).to_bytes()
    }

    pub fn sha_then_keccak(env: Env, bytes: Bytes) -> BytesN<32> {
        let digest: Bytes = env.crypto().sha256(&bytes).to_bytes().into();
        env.crypto().keccak256(&digest).to_bytes()
    }

    pub fn keccak_then_sha(env: Env, bytes: Bytes) -> BytesN<32> {
        let digest: Bytes = env.crypto().keccak256(&bytes).to_bytes().into();
        env.crypto().sha256(&digest).to_bytes()
    }
}
