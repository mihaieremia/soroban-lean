#![no_std]

use soroban_sdk::{contract, contractimpl, Bytes, Env, String};

#[contract]
pub struct BytesBuffer;

#[contractimpl]
impl BytesBuffer {
    pub fn empty(env: Env) -> Bytes {
        Bytes::new(&env)
    }

    pub fn from_mem(env: Env) -> Bytes {
        Bytes::from_array(&env, &[0, 128, 255])
    }

    pub fn copy_to_mem(bytes: Bytes) -> Bytes {
        let mut copied = [0; 3];
        bytes.copy_into_slice(&mut copied);
        Bytes::from_array(bytes.env(), &copied)
    }

    pub fn copy_from_mem(mut bytes: Bytes, offset: u32) -> Bytes {
        bytes.copy_from_slice(offset, &[0xab, 0xcd]);
        bytes
    }

    pub fn put(mut bytes: Bytes, index: u32, byte: u32) -> Bytes {
        bytes.set(index, byte as u8);
        bytes
    }

    pub fn get(bytes: Bytes, index: u32) -> u32 {
        bytes.get_unchecked(index).into()
    }

    pub fn del(mut bytes: Bytes, index: u32) -> Bytes {
        bytes.remove_unchecked(index);
        bytes
    }

    pub fn len(bytes: Bytes) -> u32 {
        bytes.len()
    }

    pub fn push(mut bytes: Bytes, byte: u32) -> Bytes {
        bytes.push_back(byte as u8);
        bytes
    }

    pub fn pop(mut bytes: Bytes) -> Bytes {
        bytes.pop_back_unchecked();
        bytes
    }

    pub fn front(bytes: Bytes) -> u32 {
        bytes.first_unchecked().into()
    }

    pub fn back(bytes: Bytes) -> u32 {
        bytes.last_unchecked().into()
    }

    pub fn insert(mut bytes: Bytes, index: u32, byte: u32) -> Bytes {
        bytes.insert(index, byte as u8);
        bytes
    }

    pub fn append(mut bytes: Bytes, suffix: Bytes) -> Bytes {
        bytes.append(&suffix);
        bytes
    }

    pub fn slice(bytes: Bytes, start: u32, end: u32) -> Bytes {
        bytes.slice(start..end)
    }

    pub fn to_string(bytes: Bytes) -> String {
        bytes.to_string()
    }

    pub fn string_roundtrip(bytes: Bytes) -> Bytes {
        Bytes::from(&bytes.to_string())
    }

    pub fn put_and_original(original: Bytes, index: u32, byte: u32) -> Bytes {
        let mut changed = original.clone();
        changed.set(index, byte as u8);
        changed.append(&original);
        changed
    }

    pub fn copy_from_and_original(original: Bytes, offset: u32) -> Bytes {
        let mut changed = original.clone();
        changed.copy_from_slice(offset, &[0xab, 0xcd]);
        changed.append(&original);
        changed
    }
}
