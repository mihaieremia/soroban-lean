#![no_std]

use soroban_sdk::{
    contract, contractimpl,
    xdr::{FromXdr, ToXdr},
    Bytes, Env, Error, IntoVal, String, TryFromVal, Val,
};

#[cfg(target_family = "wasm")]
#[link(wasm_import_module = "b")]
extern "C" {
    #[link_name = "g"]
    fn copy_string_to_memory(string: u64, start: u64, destination: u64, count: u64) -> u64;
    #[link_name = "i"]
    fn new_string_from_memory(start: u64, count: u64) -> u64;
}

#[cfg(target_family = "wasm")]
fn u32_payload(env: &Env, value: u32) -> u64 {
    let value: Val = value.into_val(env);
    value.get_payload()
}

#[contract]
pub struct XdrValues;

#[contractimpl]
impl XdrValues {
    pub fn encode(env: Env, value: Val) -> Bytes {
        value.to_xdr(&env)
    }

    pub fn decode(env: Env, bytes: Bytes) -> Val {
        Val::from_xdr(&env, &bytes).unwrap()
    }

    pub fn reencode(env: Env, bytes: Bytes) -> Bytes {
        Val::from_xdr(&env, &bytes).unwrap().to_xdr(&env)
    }

    pub fn greeting(env: Env) -> String {
        String::from_str(&env, "Soroban XDR")
    }

    pub fn string_length(_env: Env, string: String) -> u32 {
        string.len()
    }

    #[cfg(target_family = "wasm")]
    pub fn string_from_bytes(env: Env, bytes: Bytes) -> String {
        let mut buffer = [0u8; 16];
        let length = bytes.len();
        bytes.copy_into_slice(&mut buffer[..length as usize]);
        // The live buffer contains exactly length initialized bytes.
        let raw = unsafe {
            new_string_from_memory(
                u32_payload(&env, buffer.as_ptr() as u32),
                u32_payload(&env, length),
            )
        };
        String::try_from_val(&env, &Val::from_payload(raw)).unwrap()
    }

    #[cfg(target_family = "wasm")]
    pub fn copy_string_slice(env: Env, string: String, start: u32, count: u32) -> Bytes {
        let mut buffer = [0x5au8; 8];
        let destination = &mut buffer[1..7][..count as usize];
        // Write only to the selected subrange, leaving the surrounding bytes intact.
        unsafe {
            copy_string_to_memory(
                string.to_val().get_payload(),
                u32_payload(&env, start),
                u32_payload(&env, destination.as_mut_ptr() as u32),
                u32_payload(&env, count),
            );
        }
        Bytes::from_slice(&env, &buffer)
    }

    pub fn fail(env: Env, error: Error) {
        env.panic_with_error(error)
    }
}
