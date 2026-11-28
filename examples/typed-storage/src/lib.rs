#![no_std]

use soroban_sdk::{
    contract, contractimpl, contracttype, symbol_short, vec, Address, Bytes, Env, IntoVal, Map,
    Symbol, Val, Vec, U256,
};

#[contract]
pub struct TypedStorage;

#[contracttype]
#[derive(Clone)]
pub struct RecordKey {
    namespace: Symbol,
    shard: u64,
}

#[cfg(target_family = "wasm")]
#[link(wasm_import_module = "i")]
extern "C" {
    #[link_name = "_"]
    fn make_u64_object(value: u64) -> u64;
}

#[cfg(target_family = "wasm")]
#[link(wasm_import_module = "l")]
extern "C" {
    #[link_name = "1"]
    fn get_contract_data(key: u64, storage: u64) -> u64;
}

#[cfg(target_family = "wasm")]
fn boxed_u64(_env: &Env, number: u64) -> Val {
    // This constructor returns a typed U64Object even when the number fits inline.
    Val::from_payload(unsafe { make_u64_object(number) })
}

#[cfg(not(target_family = "wasm"))]
fn boxed_u64(env: &Env, number: u64) -> Val {
    number.into_val(env)
}

fn composite_key(env: &Env, form: u32, index: u64, alternate: bool) -> Val {
    if alternate {
        // Allocate a different object before rebuilding the logical key.
        let _noise = Bytes::from_slice(env, b"unrelated");
    }
    let index_val: Val = if alternate {
        boxed_u64(env, index)
    } else {
        index.into_val(env)
    };
    match form {
        0 => {
            let key: Vec<Val> = vec![env, symbol_short!("Position").into_val(env), index_val];
            key.into_val(env)
        }
        1 => RecordKey {
            namespace: Symbol::new(env, "portfolio_long"),
            shard: index,
        }
        .into_val(env),
        _ => {
            let mut key = Map::<Symbol, Val>::new(env);
            let leg: Vec<Val> = vec![
                env,
                index_val,
                Bytes::from_slice(env, &[0, 255]).into_val(env),
            ];
            if alternate {
                key.set(symbol_short!("portfolio"), leg.into_val(env));
                key.set(symbol_short!("index"), index_val);
            } else {
                key.set(symbol_short!("index"), index_val);
                key.set(symbol_short!("portfolio"), leg.into_val(env));
            }
            key.into_val(env)
        }
    }
}

fn write(env: &Env, durability: u32, key: Val, value: Val) {
    match durability {
        0 => env.storage().temporary().set(&key, &value),
        1 => env.storage().persistent().set(&key, &value),
        _ => env.storage().instance().set(&key, &value),
    }
}

fn read(env: &Env, durability: u32, key: Val) -> Val {
    match durability {
        0 => env.storage().temporary().get(&key),
        1 => env.storage().persistent().get(&key),
        _ => env.storage().instance().get(&key),
    }
    .unwrap_or_else(|| Val::VOID.to_val())
}

fn remove(env: &Env, durability: u32, key: Val) {
    match durability {
        0 => env.storage().temporary().remove(&key),
        1 => env.storage().persistent().remove(&key),
        _ => env.storage().instance().remove(&key),
    }
}

#[contractimpl]
impl TypedStorage {
    pub fn put(env: Env, durability: u32, key: Val, value: Val) -> Val {
        write(&env, durability, key, value);
        value
    }

    pub fn get(env: Env, durability: u32, key: Val) -> Val {
        read(&env, durability, key)
    }

    pub fn get_strict(env: Env, durability: u32, key: Val) -> Val {
        #[cfg(target_family = "wasm")]
        {
            let _ = env;
            // A Val and the selected storage type match the direct host signature.
            Val::from_payload(unsafe { get_contract_data(key.get_payload(), durability.into()) })
        }
        #[cfg(not(target_family = "wasm"))]
        read(&env, durability, key)
    }

    pub fn has(env: Env, durability: u32, key: Val) -> bool {
        match durability {
            0 => env.storage().temporary().has(&key),
            1 => env.storage().persistent().has(&key),
            _ => env.storage().instance().has(&key),
        }
    }

    pub fn del(env: Env, durability: u32, key: Val) {
        remove(&env, durability, key);
    }

    pub fn put_boxed(env: Env, durability: u32, index: u64, value: Val) -> Val {
        write(&env, durability, boxed_u64(&env, index), value);
        value
    }

    pub fn get_boxed(env: Env, durability: u32, index: u64) -> Val {
        read(&env, durability, boxed_u64(&env, index))
    }

    pub fn boxed_value_reads(env: Env, durability: u32, key: Val, number: u64) -> Vec<Val> {
        let boxed = boxed_u64(&env, number);
        write(&env, durability, key, boxed);
        let first = read(&env, durability, key);
        let second = read(&env, durability, key);
        let first_tag = (first.get_payload() & 255) as u32;
        let second_tag = (second.get_payload() & 255) as u32;
        let fresh = first_tag == 64
            && second_tag == 64
            && first.get_payload() != boxed.get_payload()
            && second.get_payload() != boxed.get_payload()
            && first.get_payload() != second.get_payload();
        vec![
            &env,
            first_tag.into_val(&env),
            second_tag.into_val(&env),
            fresh.into_val(&env),
            first,
            second,
        ]
    }

    pub fn get_value_wire(env: Env, durability: u32, key: Val) -> Vec<Val> {
        let value = read(&env, durability, key);
        let tag = (value.get_payload() & 255) as u32;
        vec![&env, tag.into_val(&env), value]
    }

    pub fn put_composite(
        env: Env,
        durability: u32,
        form: u32,
        index: u64,
        alternate: bool,
        value: Val,
    ) -> Val {
        let key = composite_key(&env, form, index, alternate);
        write(&env, durability, key, value);
        value
    }

    pub fn get_composite(env: Env, durability: u32, form: u32, index: u64, alternate: bool) -> Val {
        let key = composite_key(&env, form, index, alternate);
        read(&env, durability, key)
    }

    pub fn composite(env: Env, form: u32, index: u64, alternate: bool) -> Val {
        composite_key(&env, form, index, alternate)
    }

    pub fn del_composite(env: Env, durability: u32, form: u32, index: u64, alternate: bool) {
        let key = composite_key(&env, form, index, alternate);
        remove(&env, durability, key);
    }

    pub fn put_composite_value(
        env: Env,
        durability: u32,
        key: Val,
        form: u32,
        index: u64,
        alternate: bool,
    ) -> Val {
        let value = composite_key(&env, form, index, alternate);
        write(&env, durability, key, value);
        value
    }

    pub fn late_auth(env: Env, who: Address, durability: u32, key: Val, value: Val) -> Val {
        write(&env, durability, key, value);
        who.require_auth();
        value
    }

    pub fn late_overflow(
        env: Env,
        durability: u32,
        write_key: Val,
        value: Val,
        delete_key: Val,
    ) -> U256 {
        write(&env, durability, write_key, value);
        remove(&env, durability, delete_key);
        U256::from_parts(&env, u64::MAX, u64::MAX, u64::MAX, u64::MAX).add(&U256::from_u32(&env, 1))
    }

    pub fn extend(env: Env, durability: u32, key: Val, threshold: u32, extend_to: u32) {
        if durability == 0 {
            env.storage()
                .temporary()
                .extend_ttl(&key, threshold, extend_to);
        } else {
            env.storage()
                .persistent()
                .extend_ttl(&key, threshold, extend_to);
        }
    }

    pub fn extend_v2(env: Env, key: Val, extend_to: u32, minimum: u32, maximum: u32) {
        env.storage()
            .persistent()
            .extend_ttl_with_limits(&key, extend_to, minimum, maximum);
    }
}
