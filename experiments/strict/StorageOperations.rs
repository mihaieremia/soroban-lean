#![no_std]
use soroban_sdk::{contract,contractimpl,contracttype,Env};
#[contracttype]
pub enum DataKey { Amount }
#[contract]
pub struct Registry;
#[contractimpl]
impl Registry {
    pub fn remove_persistent(env: Env) { env.storage().persistent().remove(&DataKey::Amount) }
    pub fn has_persistent(env: Env) -> bool { env.storage().persistent().has(&DataKey::Amount) }
    pub fn get_persistent(env: Env) -> Option<i128> { env.storage().persistent().get(&DataKey::Amount) }
    pub fn remove_temporary(env: Env) { env.storage().temporary().remove(&DataKey::Amount) }
    pub fn has_temporary(env: Env) -> bool { env.storage().temporary().has(&DataKey::Amount) }
    pub fn get_temporary(env: Env) -> Option<i128> { env.storage().temporary().get(&DataKey::Amount) }
    pub fn remove_instance(env: Env) { env.storage().instance().remove(&DataKey::Amount) }
    pub fn has_instance(env: Env) -> bool { env.storage().instance().has(&DataKey::Amount) }
    pub fn get_instance(env: Env) -> Option<i128> { env.storage().instance().get(&DataKey::Amount) }
}
