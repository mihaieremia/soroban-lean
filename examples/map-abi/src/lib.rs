#![no_std]

use soroban_sdk::{contract, contractimpl, Bytes, Env, IntoVal, Map, Symbol, Val, Vec};

#[cfg(target_family = "wasm")]
#[link(wasm_import_module = "m")]
extern "C" {
    #[link_name = "5"]
    fn map_key_at(map: u64, position: u64) -> u64;
    #[link_name = "6"]
    fn map_value_at(map: u64, position: u64) -> u64;
    #[link_name = "9"]
    fn map_new_from_memory(keys: u64, values: u64, count: u64) -> u64;
    #[link_name = "a"]
    fn map_unpack_to_memory(map: u64, keys: u64, values: u64, count: u64) -> u64;
    #[link_name = "b"]
    fn sparse_map_new_from_memory(keys: u64, values: u64, count: u64) -> u64;
    #[link_name = "c"]
    fn sparse_map_unpack_to_memory(map: u64, keys: u64, values: u64, count: u64) -> u64;
}

#[cfg(target_family = "wasm")]
#[link(wasm_import_module = "b")]
extern "C" {
    #[link_name = "h"]
    fn symbol_copy_to_memory(symbol: u64, start: u64, out: u64, count: u64) -> u64;
    #[link_name = "j"]
    fn symbol_new_from_memory(start: u64, count: u64) -> u64;
    #[link_name = "l"]
    fn symbol_len(symbol: u64) -> u64;
    #[link_name = "m"]
    fn symbol_index_in_memory(symbol: u64, keys: u64, count: u64) -> u64;
}

#[cfg(target_family = "wasm")]
#[link(wasm_import_module = "i")]
extern "C" {
    #[link_name = "_"]
    fn make_u64_object(value: u64) -> u64;
}

#[cfg(target_family = "wasm")]
#[repr(C)]
struct KeyDescriptor {
    offset: u32,
    length: u32,
}

#[cfg(target_family = "wasm")]
fn test_keys(mode: u32) -> [&'static str; 2] {
    match mode {
        1 => ["zz_long_name", "a"],
        2 => ["a", "a"],
        3 => ["b", "zz_long_name"],
        4 => ["a", "missing"],
        5 => ["!", "a"],
        6 => ["", "a"],
        7 => ["m", "z"],
        8 => ["a", "!"],
        _ => ["a", "zz_long_name"],
    }
}

#[cfg(target_family = "wasm")]
fn descriptors(keys: [&str; 2]) -> [KeyDescriptor; 2] {
    keys.map(|key| KeyDescriptor {
        offset: key.as_ptr() as u32,
        length: key.len() as u32,
    })
}

#[cfg(target_family = "wasm")]
fn u32_payload(env: &Env, value: u32) -> u64 {
    let val: Val = value.into_val(env);
    val.get_payload()
}

#[cfg(target_family = "wasm")]
fn from_memory<const SPARSE: bool, const N: usize>(
    env: &Env,
    keys: &[KeyDescriptor; N],
    values: &[Val; N],
) -> Map<Val, Val> {
    let keys_position = u32_payload(env, keys.as_ptr() as u32);
    let values_position = u32_payload(env, values.as_ptr() as u32);
    let count = u32_payload(env, N as u32);
    // The live arrays contain N pointer/length descriptors and N Val payloads.
    let raw = unsafe {
        if SPARSE {
            sparse_map_new_from_memory(keys_position, values_position, count)
        } else {
            map_new_from_memory(keys_position, values_position, count)
        }
    };
    soroban_sdk::TryFromVal::try_from_val(env, &Val::from_payload(raw)).unwrap()
}

#[cfg(target_family = "wasm")]
fn unpack<const SPARSE: bool, const N: usize>(
    env: &Env,
    map: &Map<Val, Val>,
    keys: &[KeyDescriptor; N],
) -> [Val; N] {
    let mut values = [Val::VOID.to_val(); N];
    let map = map.to_val().get_payload();
    let keys_position = u32_payload(env, keys.as_ptr() as u32);
    let values_position = u32_payload(env, values.as_mut_ptr() as u32);
    let count = u32_payload(env, N as u32);
    // The destination has room for the complete output of N guest Vals.
    unsafe {
        if SPARSE {
            sparse_map_unpack_to_memory(map, keys_position, values_position, count)
        } else {
            map_unpack_to_memory(map, keys_position, values_position, count)
        }
    };
    values
}

#[cfg(target_family = "wasm")]
fn forced_object(env: &Env) -> Val {
    // A raw object constructor preserves the object representation even for 1.
    let object = Val::from_payload(unsafe { make_u64_object(1) });
    let _: u64 = soroban_sdk::TryFromVal::try_from_val(env, &object).unwrap();
    object
}

#[cfg(target_family = "wasm")]
fn alias_report<const N: usize>(env: &Env, original: Val, copies: [Val; N]) -> Vec<Val> {
    const U64_OBJECT_TAG: u8 = 64;
    let original = original.get_payload();
    let payloads = copies.map(Val::get_payload);
    let fresh = original as u8 == U64_OBJECT_TAG
        && payloads.iter().enumerate().all(|(index, payload)| {
            *payload as u8 == U64_OBJECT_TAG
                && *payload != original
                && !payloads[..index].contains(payload)
        });
    let mut result = Vec::from_array(env, copies);
    result.push_back(fresh.into_val(env));
    result
}

#[cfg(target_family = "wasm")]
fn symbol_object(env: &Env, bytes: &Bytes) -> u64 {
    let mut data = [0; 40];
    let data = &mut data[..bytes.len() as usize];
    bytes.copy_into_slice(data);
    // The live slice has exactly the length supplied to the symbol constructor.
    unsafe {
        symbol_new_from_memory(
            u32_payload(env, data.as_ptr() as u32),
            u32_payload(env, data.len() as u32),
        )
    }
}

#[contract]
pub struct MapAbi;

#[contractimpl]
impl MapAbi {
    pub fn empty(env: Env) -> Map<Val, Val> {
        Map::new(&env)
    }

    pub fn put(mut values: Map<Val, Val>, key: Val, value: Val) -> Map<Val, Val> {
        values.set(key, value);
        values
    }

    pub fn put_clone(env: Env, values: Map<Val, Val>, key: Val, value: Val) -> Vec<Val> {
        let mut changed = values.clone();
        changed.set(key, value);
        Vec::from_array(&env, [values.to_val(), changed.to_val()])
    }

    pub fn get(values: Map<Val, Val>, key: Val) -> Val {
        values.get_unchecked(key)
    }

    pub fn get_opt(values: Map<Val, Val>, key: Val) -> Option<Val> {
        values.get(key)
    }

    pub fn delete(mut values: Map<Val, Val>, key: Val) -> Map<Val, Val> {
        values.remove_unchecked(key);
        values
    }

    pub fn length(values: Map<Val, Val>) -> u32 {
        values.len()
    }

    pub fn has(values: Map<Val, Val>, key: Val) -> bool {
        values.contains_key(key)
    }

    pub fn keys(values: Map<Val, Val>) -> Vec<Val> {
        values.keys()
    }

    pub fn values(values: Map<Val, Val>) -> Vec<Val> {
        values.values()
    }

    pub fn entries(env: Env, values: Map<Val, Val>) -> Vec<Val> {
        let mut out = Vec::new(&env);
        for (key, value) in values {
            out.push_back(Vec::from_array(&env, [key, value]).to_val());
        }
        out
    }

    #[cfg(target_family = "wasm")]
    pub fn key_at(env: Env, values: Map<Val, Val>, position: u32) -> Val {
        let map = values.to_val().get_payload();
        let position = u32_payload(&env, position);
        Val::from_payload(unsafe { map_key_at(map, position) })
    }

    #[cfg(target_family = "wasm")]
    pub fn value_at(env: Env, values: Map<Val, Val>, position: u32) -> Val {
        let map = values.to_val().get_payload();
        let position = u32_payload(&env, position);
        Val::from_payload(unsafe { map_value_at(map, position) })
    }

    #[cfg(target_family = "wasm")]
    pub fn dense_new(env: Env, mode: u32, first: Val, second: Val) -> Map<Val, Val> {
        from_memory::<false, 2>(&env, &descriptors(test_keys(mode)), &[first, second])
    }

    #[cfg(target_family = "wasm")]
    pub fn sparse_new(env: Env, mode: u32, first: Val, second: Val) -> Map<Val, Val> {
        from_memory::<true, 2>(&env, &descriptors(test_keys(mode)), &[first, second])
    }

    #[cfg(target_family = "wasm")]
    pub fn dense_empty(env: Env) -> Map<Val, Val> {
        from_memory::<false, 0>(&env, &[], &[])
    }

    #[cfg(target_family = "wasm")]
    pub fn sparse_empty(env: Env) -> Map<Val, Val> {
        from_memory::<true, 0>(&env, &[], &[])
    }

    #[cfg(target_family = "wasm")]
    pub fn dense_unpack(env: Env, values: Map<Val, Val>, mode: u32) -> Vec<Val> {
        Vec::from_array(
            &env,
            unpack::<false, 2>(&env, &values, &descriptors(test_keys(mode))),
        )
    }

    #[cfg(target_family = "wasm")]
    pub fn sparse_unpack(env: Env, values: Map<Val, Val>, mode: u32) -> Vec<Val> {
        Vec::from_array(
            &env,
            unpack::<true, 2>(&env, &values, &descriptors(test_keys(mode))),
        )
    }

    #[cfg(target_family = "wasm")]
    pub fn dense_unpack_empty(env: Env, values: Map<Val, Val>) -> Vec<Val> {
        Vec::from_array(&env, unpack::<false, 0>(&env, &values, &[]))
    }

    #[cfg(target_family = "wasm")]
    pub fn sparse_unpack_empty(env: Env, values: Map<Val, Val>) -> Vec<Val> {
        Vec::from_array(&env, unpack::<true, 0>(&env, &values, &[]))
    }

    #[cfg(target_family = "wasm")]
    pub fn get_aliases(env: Env) -> Vec<Val> {
        let original = forced_object(&env);
        let key: Val = 7_u32.into_val(&env);
        let mut map = Map::new(&env);
        map.set(key, original);
        alias_report(
            &env,
            original,
            [map.get_unchecked(key), map.get_unchecked(key)],
        )
    }

    #[cfg(target_family = "wasm")]
    pub fn replaced_key_alias(env: Env) -> Vec<Val> {
        let original = forced_object(&env);
        let inline: Val = 1_u64.into_val(&env);
        let mut map = Map::new(&env);
        map.set(inline, Val::VOID.to_val());
        map.set(original, true.into_val(&env));
        let (stored, _) = map.iter().next().unwrap();
        let mut out = alias_report(&env, original, [stored]);
        out.push_back(map.len().into_val(&env));
        out
    }

    #[cfg(target_family = "wasm")]
    pub fn unpack_aliases(env: Env, sparse: bool) -> Vec<Val> {
        let original = forced_object(&env);
        let keys = descriptors(test_keys(0));
        let map = from_memory::<false, 2>(&env, &keys, &[original, original]);
        let [first, second] = if sparse {
            unpack::<true, 2>(&env, &map, &keys)
        } else {
            unpack::<false, 2>(&env, &map, &keys)
        };
        let [third, fourth] = if sparse {
            unpack::<true, 2>(&env, &map, &keys)
        } else {
            unpack::<false, 2>(&env, &map, &keys)
        };
        alias_report(&env, original, [first, second, third, fourth])
    }

    #[cfg(target_family = "wasm")]
    pub fn symbol_new(env: Env, bytes: Bytes) -> Symbol {
        soroban_sdk::TryFromVal::try_from_val(&env, &Val::from_payload(symbol_object(&env, &bytes)))
            .unwrap()
    }

    #[cfg(target_family = "wasm")]
    pub fn symbol_measure(env: Env, bytes: Bytes) -> u32 {
        let object = symbol_object(&env, &bytes);
        let length = Val::from_payload(unsafe { symbol_len(object) });
        soroban_sdk::TryFromVal::try_from_val(&env, &length).unwrap()
    }

    #[cfg(target_family = "wasm")]
    pub fn symbol_window(env: Env, bytes: Bytes, start: u32, count: u32) -> Bytes {
        let object = symbol_object(&env, &bytes);
        let mut destination = [0; 32];
        let destination = &mut destination[..count as usize];
        // The destination slice has room for exactly one byte per symbol character.
        unsafe {
            symbol_copy_to_memory(
                object,
                u32_payload(&env, start),
                u32_payload(&env, destination.as_mut_ptr() as u32),
                u32_payload(&env, count),
            )
        };
        Bytes::from_slice(&env, destination)
    }

    #[cfg(target_family = "wasm")]
    pub fn symbol_index(env: Env, symbol: Symbol, mode: u32) -> u32 {
        let keys = descriptors(test_keys(mode));
        let raw = unsafe {
            symbol_index_in_memory(
                symbol.to_val().get_payload(),
                u32_payload(&env, keys.as_ptr() as u32),
                u32_payload(&env, keys.len() as u32),
            )
        };
        soroban_sdk::TryFromVal::try_from_val(&env, &Val::from_payload(raw)).unwrap()
    }
}
