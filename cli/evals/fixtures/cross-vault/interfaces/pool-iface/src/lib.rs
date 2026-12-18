#![no_std]
//! Shared cross-contract interface for `cross-vault`.
use soroban_sdk::{contractclient, contracterror, Address, Env};

#[contracterror]
#[derive(Copy, Clone, Debug, Eq, PartialEq, PartialOrd, Ord)]
#[repr(u32)]
pub enum PoolError {
    Paused = 1,
    InsufficientLiquidity = 2,
}

#[contractclient(name = "PoolClient")]
pub trait PoolInterface {
    fn deposit(env: Env, from: Address, amount: i128) -> Result<i128, PoolError>;
    fn flash_loan(env: Env, receiver: Address, amount: i128) -> Result<i128, PoolError>;
}
