#![no_std]
use soroban_sdk::{
    storage::{Instance, Persistent, Temporary},
    Env, IntoVal, Val,
};

pub fn persistent_set<K: IntoVal<Env, Val>, V: IntoVal<Env, Val>>(p: &Persistent, k: &K, x: &V) {
    p.set(k, x)
}

pub fn temporary_set<K: IntoVal<Env, Val>, V: IntoVal<Env, Val>>(p: &Temporary, k: &K, x: &V) {
    p.set(k, x)
}

pub fn instance_set<K: IntoVal<Env, Val>, V: IntoVal<Env, Val>>(p: &Instance, k: &K, x: &V) {
    p.set(k, x)
}
