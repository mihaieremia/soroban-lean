#![no_std]
use soroban_sdk::{Address, Env, Val, ConversionError, TryFromVal};
pub fn encode(env: &Env, a: &Address) -> Result<Val, ConversionError> { Val::try_from_val(env, a) }
pub fn decode(env: &Env, v: &Val) -> Result<Address, ConversionError> { Address::try_from_val(env, v) }
