#![no_std]

use soroban_sdk::{contract, contractimpl, Address, Env};

#[contract]
pub struct ContractTtl;

#[contractimpl]
impl ContractTtl {
    pub fn current(env: Env, threshold: u32, extend_to: u32) {
        env.storage().instance().extend_ttl(threshold, extend_to);
    }

    pub fn both(env: Env, threshold: u32, extend_to: u32) {
        env.deployer()
            .extend_ttl(env.current_contract_address(), threshold, extend_to);
    }

    pub fn instance(env: Env, threshold: u32, extend_to: u32) {
        env.deployer().extend_ttl_for_contract_instance(
            env.current_contract_address(),
            threshold,
            extend_to,
        );
    }

    pub fn code(env: Env, threshold: u32, extend_to: u32) {
        env.deployer()
            .extend_ttl_for_code(env.current_contract_address(), threshold, extend_to);
    }

    pub fn address_instance(env: Env, address: Address, threshold: u32, extend_to: u32) {
        env.deployer()
            .extend_ttl_for_contract_instance(address, threshold, extend_to);
    }

    pub fn limits_both(env: Env, extend_to: u32, min_extension: u32, max_extension: u32) {
        env.storage()
            .instance()
            .extend_ttl_with_limits(extend_to, min_extension, max_extension);
    }

    pub fn limits_instance(env: Env, extend_to: u32, min_extension: u32, max_extension: u32) {
        env.deployer().extend_ttl_for_contract_instance_with_limits(
            env.current_contract_address(),
            extend_to,
            min_extension,
            max_extension,
        );
    }

    pub fn limits_code(env: Env, extend_to: u32, min_extension: u32, max_extension: u32) {
        env.deployer().extend_ttl_for_code_with_limits(
            env.current_contract_address(),
            extend_to,
            min_extension,
            max_extension,
        );
    }

    pub fn extend_then_panic(env: Env, threshold: u32, extend_to: u32) {
        env.storage().instance().extend_ttl(threshold, extend_to);
        panic!("deliberate TTL rollback fixture");
    }

    pub fn extend_then_reject(env: Env, threshold: u32, extend_to: u32) {
        let address = env.current_contract_address();
        let deployer = env.deployer();
        deployer.extend_ttl_for_contract_instance(address.clone(), threshold, extend_to);
        deployer.extend_ttl_for_code(address, 1, 0);
    }
}
