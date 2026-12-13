#![no_std]
use soroban_env_common::Env;
use soroban_sdk::{ConversionError, IntoVal, TryFromVal, Val};

pub fn encode_u32<E: Env>(env: &E, x: &u32) -> Val { x.into_val(env) }
pub fn decode_u32<E: Env>(env: &E, x: &Val) -> Result<u32, ConversionError> {
    <u32>::try_from_val(env, x)
}

pub fn encode_i32<E: Env>(env: &E, x: &i32) -> Val { x.into_val(env) }
pub fn decode_i32<E: Env>(env: &E, x: &Val) -> Result<i32, ConversionError> {
    <i32>::try_from_val(env, x)
}

pub fn encode_bool<E: Env>(env: &E, x: &bool) -> Val { x.into_val(env) }
pub fn decode_bool<E: Env>(env: &E, x: &Val) -> Result<bool, ConversionError> {
    <bool>::try_from_val(env, x)
}

pub fn encode_unit<E: Env>(env: &E, x: &()) -> Val { x.into_val(env) }
pub fn decode_unit<E: Env>(env: &E, x: &Val) -> Result<(), ConversionError> {
    <()>::try_from_val(env, x)
}

pub fn encode_option<E: Env>(env: &E, x: &Option<u32>) -> Val { x.into_val(env) }
pub fn decode_option<E: Env>(env: &E, x: &Val) -> Result<Option<u32>, ConversionError> {
    <Option<u32>>::try_from_val(env, x)
}
