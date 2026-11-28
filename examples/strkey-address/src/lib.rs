#![no_std]

use soroban_sdk::{contract, contractimpl, Address, Bytes, String};

#[contract]
pub struct StrkeyAddress;

#[contractimpl]
impl StrkeyAddress {
    pub fn from_string(input: String) -> Address {
        Address::from_string(&input)
    }

    pub fn from_bytes(input: Bytes) -> Address {
        Address::from_string_bytes(&input)
    }

    pub fn roundtrip(input: String) -> String {
        Address::from_string(&input).to_string()
    }
}
