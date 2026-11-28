#![no_std]

use core::cmp::Ordering;
use soroban_sdk::{contract, contractimpl, Env, IntoVal, Val, Vec};

#[cfg(target_family = "wasm")]
#[link(wasm_import_module = "v")]
extern "C" {
    #[link_name = "h"]
    fn unpack_vector(vector: u64, destination: u64, count: u64) -> u64;
}

#[cfg(target_family = "wasm")]
#[link(wasm_import_module = "x")]
extern "C" {
    #[link_name = "0"]
    fn compare_objects(left: u64, right: u64) -> i64;
}

#[cfg(target_family = "wasm")]
#[link(wasm_import_module = "i")]
extern "C" {
    #[link_name = "_"]
    fn make_u64_object(value: u64) -> u64;
}

#[cfg(target_family = "wasm")]
fn unpack_pair_values(env: &Env, values: &Vec<Val>) -> [Val; 2] {
    let mut pair = [Val::VOID.to_val(); 2];
    let position = u32::try_from(pair.as_mut_ptr() as usize).unwrap();
    let position: Val = position.into_val(env);
    let count: Val = 2_u32.into_val(env);
    // The host checks length before writing. A successful call writes
    // exactly two Val payloads into this aligned, live stack array.
    unsafe {
        unpack_vector(
            values.to_val().get_payload(),
            position.get_payload(),
            count.get_payload(),
        );
    }
    pair
}

#[cfg(target_family = "wasm")]
fn report_aliases<const N: usize>(env: &Env, original: Val, copies: [Val; N]) -> Vec<Val> {
    const U64_OBJECT_TAG: u8 = 64;
    let original = original.get_payload();
    let payloads = copies.map(Val::get_payload);
    let distinct_objects = original as u8 == U64_OBJECT_TAG
        && payloads.iter().enumerate().all(|(index, payload)| {
            *payload as u8 == U64_OBJECT_TAG
                && *payload != original
                && !payloads[..index].contains(payload)
        });
    let mut result = Vec::from_array(env, copies);
    result.push_back(distinct_objects.into_val(env));
    result
}

#[contract]
pub struct VectorAbi;

#[contractimpl]
impl VectorAbi {
    pub fn empty(env: Env) -> Vec<Val> {
        Vec::new(&env)
    }

    pub fn pair(env: Env, first: Val, second: Val) -> Vec<Val> {
        Vec::from_array(&env, [first, second])
    }

    pub fn set(mut values: Vec<Val>, index: u32, item: Val) -> Vec<Val> {
        values.set(index, item);
        values
    }

    pub fn set_clone(env: Env, values: Vec<Val>, index: u32, item: Val) -> Vec<Val> {
        let mut changed = values.clone();
        changed.set(index, item);
        Vec::from_array(&env, [values.to_val(), changed.to_val()])
    }

    pub fn get(values: Vec<Val>, index: u32) -> Val {
        values.get_unchecked(index)
    }

    pub fn get_opt(values: Vec<Val>, index: u32) -> Option<Val> {
        values.get(index)
    }

    pub fn delete(mut values: Vec<Val>, index: u32) -> Vec<Val> {
        values.remove_unchecked(index);
        values
    }

    pub fn length(values: Vec<Val>) -> u32 {
        values.len()
    }

    pub fn push_front(mut values: Vec<Val>, item: Val) -> Vec<Val> {
        values.push_front(item);
        values
    }

    pub fn push_back(mut values: Vec<Val>, item: Val) -> Vec<Val> {
        values.push_back(item);
        values
    }

    pub fn pop_front(env: Env, mut values: Vec<Val>) -> Vec<Val> {
        let removed = values.pop_front_unchecked();
        Vec::from_array(&env, [removed, values.to_val()])
    }

    pub fn pop_back(env: Env, mut values: Vec<Val>) -> Vec<Val> {
        let removed = values.pop_back_unchecked();
        Vec::from_array(&env, [removed, values.to_val()])
    }

    pub fn front(values: Vec<Val>) -> Val {
        values.first_unchecked()
    }

    pub fn back(values: Vec<Val>) -> Val {
        values.last_unchecked()
    }

    pub fn insert(mut values: Vec<Val>, index: u32, item: Val) -> Vec<Val> {
        values.insert(index, item);
        values
    }

    pub fn append(mut first: Vec<Val>, second: Vec<Val>) -> Vec<Val> {
        first.append(&second);
        first
    }

    pub fn slice(values: Vec<Val>, start: u32, end: u32) -> Vec<Val> {
        values.slice(start..end)
    }

    pub fn first_index(values: Vec<Val>, item: Val) -> Option<u32> {
        values.first_index_of(item)
    }

    pub fn last_index(values: Vec<Val>, item: Val) -> Option<u32> {
        values.last_index_of(item)
    }

    pub fn binary_search(env: Env, values: Vec<Val>, item: Val) -> Vec<Val> {
        let (found, index) = match values.binary_search(item) {
            Ok(index) => (true, index),
            Err(index) => (false, index),
        };
        Vec::from_array(&env, [found.into_val(&env), index.into_val(&env)])
    }

    pub fn compare_vec(left: Vec<Val>, right: Vec<Val>) -> i64 {
        match left.cmp(&right) {
            Ordering::Less => -1,
            Ordering::Equal => 0,
            Ordering::Greater => 1,
        }
    }

    #[cfg(target_family = "wasm")]
    pub fn compare_val(left: Val, right: Val) -> i64 {
        // Both Val inputs came from the contract ABI. The host decides
        // whether their types admit a direct object comparison.
        unsafe { compare_objects(left.get_payload(), right.get_payload()) }
    }

    #[cfg(target_family = "wasm")]
    pub fn get_object_aliases(env: Env) -> Vec<Val> {
        // The raw constructor allocates a U64Object even though 1 fits inline.
        let original = Val::from_payload(unsafe { make_u64_object(1) });
        let values = Vec::from_array(&env, [original]);
        let first = values.get_unchecked(0);
        let second = values.get_unchecked(0);
        report_aliases(&env, original, [first, second])
    }

    #[cfg(target_family = "wasm")]
    pub fn unpack_object_aliases(env: Env) -> Vec<Val> {
        let original = Val::from_payload(unsafe { make_u64_object(1) });
        let values = Vec::from_array(&env, [original, original]);
        let [first, second] = unpack_pair_values(&env, &values);
        let [third, fourth] = unpack_pair_values(&env, &values);
        report_aliases(&env, original, [first, second, third, fourth])
    }

    pub fn unpack_pair(env: Env, values: Vec<Val>) -> Vec<Val> {
        #[cfg(target_family = "wasm")]
        {
            Vec::from_array(&env, unpack_pair_values(&env, &values))
        }
        #[cfg(not(target_family = "wasm"))]
        {
            assert_eq!(values.len(), 2);
            Vec::from_array(&env, [values.get_unchecked(0), values.get_unchecked(1)])
        }
    }
}
