#![no_std]
use soroban_sdk::{Env, IntoVal, Map, TryFromVal, Val};

pub fn write<K, V>(m: &mut Map<K, V>, key: K, value: V)
where
    K: IntoVal<Env, Val> + TryFromVal<Env, Val>,
    V: IntoVal<Env, Val> + TryFromVal<Env, Val>,
{
    m.set(key, value)
}

pub fn read<K, V>(m: &Map<K, V>, key: K) -> Option<V>
where
    K: IntoVal<Env, Val> + TryFromVal<Env, Val>,
    V: IntoVal<Env, Val> + TryFromVal<Env, Val>,
{
    m.get(key)
}

pub fn checked<K, V>(m: &Map<K, V>, key: K) -> Result<Option<V>, V::Error>
where
    K: IntoVal<Env, Val> + TryFromVal<Env, Val>,
    V: IntoVal<Env, Val> + TryFromVal<Env, Val>,
{
    m.try_get(key)
}
