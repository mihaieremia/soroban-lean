//! Reusable `soroban-sdk` stand-in for Charon + Aeneas extraction into `SorobanLeanAeneas`.
//!
//! Supports two extraction modes:
//! 1. **Pure / math extraction (`&Env`)**: drop-in replacement for `soroban_sdk` in pure
//!    math, rates, oracle, and transition crates.
//! 2. **Stateful audit extraction (`&mut Env`)**: mirrors `&Env` contracts in an audit
//!    crate with explicit `&mut Env` state threading so Aeneas generates stateful Lean
//!    specifications over `SorobanLean.Host.LedgerState.State` (checked against
//!    production Rust via `scripts/check_standins.py`).
#![no_std]

pub use soroban_sdk_aeneas_macros::{
    contract, contractclient, contracterror, contractevent, contractimpl, contractmeta,
    contracttrait, contracttype,
};

/// Soroban host environment handle (stateful in `&mut Env` mode, unit in pure `&Env` mode).
#[derive(Clone, Copy, Debug, Default)]
pub struct Env {
    _opaque: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Error {
    pub code: u32,
}

impl Error {
    pub const fn from_contract_error(code: u32) -> Self {
        Error { code }
    }
}

/// Error raised when converting a `Val` to a typed value fails.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConversionError;

/// Error returned by `try_invoke_contract` / `Client::try_*` on cross-contract failure.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InvokeError {
    Abort,
    Contract(u32),
}

impl From<Error> for InvokeError {
    fn from(e: Error) -> Self {
        InvokeError::Contract(e.code)
    }
}

pub mod unwrap {
    pub trait UnwrapOptimized {
        type Output;
        fn unwrap_optimized(self) -> Self::Output;
    }

    impl<T> UnwrapOptimized for Option<T> {
        type Output = T;

        fn unwrap_optimized(self) -> T {
            self.unwrap()
        }
    }

    impl<T, E: core::fmt::Debug> UnwrapOptimized for Result<T, E> {
        type Output = T;

        fn unwrap_optimized(self) -> T {
            self.unwrap()
        }
    }
}

#[macro_export]
macro_rules! panic_with_error {
    ($env:expr, $error:expr) => {{
        let _ = &$env;
        let _ = $error;
        panic!("contract error")
    }};
}

#[macro_export]
macro_rules! assert_with_error {
    ($env:expr, $cond:expr, $error:expr) => {{
        if !($cond) {
            $crate::panic_with_error!($env, $error);
        }
    }};
}

#[macro_export]
macro_rules! symbol_short {
    ($s:expr) => {{
        let _ = $s;
        $crate::Symbol::short($s)
    }};
}

#[macro_export]
macro_rules! vec {
    ($env:expr $(, $x:expr)* $(,)?) => {{
        let mut v = $crate::Vec::new($env);
        $(v.push_back($x);)*
        v
    }};
}

#[macro_export]
macro_rules! map {
    ($env:expr $(,)?) => {{
        $crate::Map::new($env)
    }};
    ($env:expr, $(($k:expr, $v:expr)),+ $(,)?) => {{
        let mut m = $crate::Map::new($env);
        $(m.set($k, $v);)*
        m
    }};
}

// ---------------------------------------------------------------------------
// 256-bit integers
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct I256 {
    _opaque: [u64; 4],
}

impl I256 {
    pub const BITS: u32 = 256;

    pub fn min_value(_env: &Env) -> Self {
        unimplemented!("host function")
    }
    pub fn max_value(_env: &Env) -> Self {
        unimplemented!("host function")
    }
    pub fn from_i32(_env: &Env, _i: i32) -> Self {
        unimplemented!("host function")
    }
    pub fn from_i128(_env: &Env, _i: i128) -> Self {
        unimplemented!("host function")
    }
    pub fn from_u128(_env: &Env, _u: u128) -> Self {
        unimplemented!("host function")
    }
    pub fn from_parts(_env: &Env, _hi_hi: i64, _hi_lo: u64, _lo_hi: u64, _lo_lo: u64) -> Self {
        unimplemented!("host function")
    }
    pub fn from_be_bytes(_env: &Env, _bytes: &Bytes) -> Self {
        unimplemented!("host function")
    }
    pub fn to_i128(&self) -> Option<i128> {
        unimplemented!("host function")
    }
    pub fn to_u128(&self) -> Option<u128> {
        unimplemented!("host function")
    }
    pub fn to_be_bytes(&self) -> Bytes {
        unimplemented!("host function")
    }
    pub fn add(&self, _other: &I256) -> I256 {
        unimplemented!("host function")
    }
    pub fn sub(&self, _other: &I256) -> I256 {
        unimplemented!("host function")
    }
    pub fn mul(&self, _other: &I256) -> I256 {
        unimplemented!("host function")
    }
    pub fn div(&self, _other: &I256) -> I256 {
        unimplemented!("host function")
    }
    pub fn rem_euclid(&self, _other: &I256) -> I256 {
        unimplemented!("host function")
    }
    pub fn pow(&self, _pow: u32) -> I256 {
        unimplemented!("host function")
    }
    pub fn shl(&self, _bits: u32) -> I256 {
        unimplemented!("host function")
    }
    pub fn shr(&self, _bits: u32) -> I256 {
        unimplemented!("host function")
    }
    pub fn checked_add(&self, _other: &I256) -> Option<I256> {
        unimplemented!("host function")
    }
    pub fn checked_sub(&self, _other: &I256) -> Option<I256> {
        unimplemented!("host function")
    }
    pub fn checked_mul(&self, _other: &I256) -> Option<I256> {
        unimplemented!("host function")
    }
    pub fn checked_div(&self, _other: &I256) -> Option<I256> {
        unimplemented!("host function")
    }
    pub fn checked_rem_euclid(&self, _other: &I256) -> Option<I256> {
        unimplemented!("host function")
    }
    pub fn checked_pow(&self, _pow: u32) -> Option<I256> {
        unimplemented!("host function")
    }
    pub fn checked_shl(&self, _bits: u32) -> Option<I256> {
        unimplemented!("host function")
    }
    pub fn checked_shr(&self, _bits: u32) -> Option<I256> {
        unimplemented!("host function")
    }
    pub fn env(&self) -> &Env {
        unimplemented!("host function")
    }
}

impl PartialEq for I256 {
    fn eq(&self, _other: &Self) -> bool {
        unimplemented!("host function")
    }
}
impl Eq for I256 {}

impl PartialOrd for I256 {
    fn partial_cmp(&self, _other: &Self) -> Option<core::cmp::Ordering> {
        unimplemented!("host function")
    }
}

impl Ord for I256 {
    fn cmp(&self, _other: &Self) -> core::cmp::Ordering {
        unimplemented!("host function")
    }
}

#[derive(Clone, Debug)]
pub struct U256 {
    _opaque: [u64; 4],
}

impl U256 {
    pub const BITS: u32 = 256;

    pub fn min_value(_env: &Env) -> Self {
        unimplemented!("host function")
    }
    pub fn max_value(_env: &Env) -> Self {
        unimplemented!("host function")
    }
    pub fn from_u32(_env: &Env, _u: u32) -> Self {
        unimplemented!("host function")
    }
    pub fn from_u128(_env: &Env, _u: u128) -> Self {
        unimplemented!("host function")
    }
    pub fn from_parts(_env: &Env, _hi_hi: u64, _hi_lo: u64, _lo_hi: u64, _lo_lo: u64) -> Self {
        unimplemented!("host function")
    }
    pub fn from_be_bytes(_env: &Env, _bytes: &Bytes) -> Self {
        unimplemented!("host function")
    }
    pub fn to_u128(&self) -> Option<u128> {
        unimplemented!("host function")
    }
    pub fn to_be_bytes(&self) -> Bytes {
        unimplemented!("host function")
    }
    pub fn add(&self, _other: &U256) -> U256 {
        unimplemented!("host function")
    }
    pub fn sub(&self, _other: &U256) -> U256 {
        unimplemented!("host function")
    }
    pub fn mul(&self, _other: &U256) -> U256 {
        unimplemented!("host function")
    }
    pub fn div(&self, _other: &U256) -> U256 {
        unimplemented!("host function")
    }
    pub fn rem_euclid(&self, _other: &U256) -> U256 {
        unimplemented!("host function")
    }
    pub fn pow(&self, _pow: u32) -> U256 {
        unimplemented!("host function")
    }
    pub fn shl(&self, _bits: u32) -> U256 {
        unimplemented!("host function")
    }
    pub fn shr(&self, _bits: u32) -> U256 {
        unimplemented!("host function")
    }
    pub fn checked_add(&self, _other: &U256) -> Option<U256> {
        unimplemented!("host function")
    }
    pub fn checked_sub(&self, _other: &U256) -> Option<U256> {
        unimplemented!("host function")
    }
    pub fn checked_mul(&self, _other: &U256) -> Option<U256> {
        unimplemented!("host function")
    }
    pub fn checked_div(&self, _other: &U256) -> Option<U256> {
        unimplemented!("host function")
    }
    pub fn checked_rem_euclid(&self, _other: &U256) -> Option<U256> {
        unimplemented!("host function")
    }
    pub fn checked_pow(&self, _pow: u32) -> Option<U256> {
        unimplemented!("host function")
    }
    pub fn checked_shl(&self, _bits: u32) -> Option<U256> {
        unimplemented!("host function")
    }
    pub fn checked_shr(&self, _bits: u32) -> Option<U256> {
        unimplemented!("host function")
    }
    pub fn env(&self) -> &Env {
        unimplemented!("host function")
    }
}

impl PartialEq for U256 {
    fn eq(&self, _other: &Self) -> bool {
        unimplemented!("host function")
    }
}
impl Eq for U256 {}

impl PartialOrd for U256 {
    fn partial_cmp(&self, _other: &Self) -> Option<core::cmp::Ordering> {
        unimplemented!("host function")
    }
}

impl Ord for U256 {
    fn cmp(&self, _other: &Self) -> core::cmp::Ordering {
        unimplemented!("host function")
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Timepoint {
    _opaque: u64,
}

impl Timepoint {
    pub fn from_unix(_env: &Env, _seconds: u64) -> Timepoint {
        unimplemented!("host function")
    }
    pub fn to_unix(&self) -> u64 {
        unimplemented!("host function")
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Duration {
    _opaque: u64,
}

impl Duration {
    pub fn from_seconds(_env: &Env, _seconds: u64) -> Duration {
        unimplemented!("host function")
    }
    pub fn to_seconds(&self) -> u64 {
        unimplemented!("host function")
    }
}

// ---------------------------------------------------------------------------
// Addresses, Symbols, Bytes, Strings, Val
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ContractExecutableRef {
    pub owner: Address,
    pub tag: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ContractExecutable {
    Wasm(BytesN<32>),
    ExternalRef(ContractExecutableRef),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Executable {
    Wasm(BytesN<32>),
    StellarAsset,
    Account,
}

#[derive(Clone, Debug)]
pub struct Address {
    _opaque: u64,
}

impl Address {
    pub fn from_str(_env: &Env, _strkey: &str) -> Address {
        unimplemented!("host function")
    }
    pub fn to_string(&self) -> String {
        unimplemented!("host function")
    }
    pub fn require_auth(&self) {
        unimplemented!("host function")
    }
    pub fn require_auth_for_args(&self, _args: Vec<Val>) {
        unimplemented!("host function")
    }
    /// Stateful Aeneas-friendly variant threading `&mut Env` directly.
    pub fn require_auth_mut(&self, _env: &mut Env) {
        unimplemented!("host function")
    }
    /// Stateful Aeneas-friendly variant threading `&mut Env` directly.
    pub fn require_auth_for_args_mut(&self, _env: &mut Env, _args: Vec<Val>) {
        unimplemented!("host function")
    }
    pub fn executable(&self) -> Option<Executable> {
        unimplemented!("host function")
    }
    pub fn exists(&self) -> bool {
        unimplemented!("host function")
    }
    pub fn from_string(_strkey: &String) -> Address {
        unimplemented!("host function")
    }
    pub fn from_string_bytes(_env: &Env, _strkey: &Bytes) -> Address {
        unimplemented!("host function")
    }
}

impl PartialEq for Address {
    fn eq(&self, _other: &Self) -> bool {
        unimplemented!("host function")
    }
}
impl Eq for Address {}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MuxedAddress {
    _opaque: u64,
}

impl MuxedAddress {
    pub fn from_str(_env: &Env, _strkey: &str) -> MuxedAddress {
        unimplemented!("host function")
    }
    pub fn from_string(_strkey: &String) -> Self {
        unimplemented!("host function")
    }
    pub fn from_string_bytes(_strkey: &Bytes) -> Self {
        unimplemented!("host function")
    }
    pub fn address(&self) -> Address {
        unimplemented!("host function")
    }
    pub fn id(&self) -> Option<u64> {
        unimplemented!("host function")
    }
    pub fn to_strkey(&self) -> String {
        unimplemented!("host function")
    }
}

impl From<&MuxedAddress> for MuxedAddress {
    fn from(address: &MuxedAddress) -> Self {
        address.clone()
    }
}

impl From<Address> for MuxedAddress {
    fn from(_address: Address) -> Self {
        unimplemented!("host function")
    }
}

impl From<&Address> for MuxedAddress {
    fn from(_address: &Address) -> Self {
        unimplemented!("host function")
    }
}

#[derive(Clone, Debug)]
pub struct Symbol {
    _opaque: u64,
}

impl Symbol {
    pub fn new(_env: &Env, _s: &str) -> Self {
        unimplemented!("host function")
    }
    pub const fn short(_s: &str) -> Self {
        Symbol { _opaque: 0 }
    }
}

impl PartialEq for Symbol {
    fn eq(&self, _other: &Self) -> bool {
        unimplemented!("host function")
    }
}
impl Eq for Symbol {}

#[derive(Clone, Debug)]
pub struct String {
    _opaque: u64,
}

impl String {
    pub fn env(&self) -> &Env {
        unimplemented!("host function")
    }
    pub fn from_str(_env: &Env, _s: &str) -> Self {
        unimplemented!("host function")
    }
    pub fn from_bytes(_env: &Env, _b: &[u8]) -> Self {
        unimplemented!("host function")
    }
    pub fn len(&self) -> u32 {
        unimplemented!("host function")
    }
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    pub fn copy_into_slice(&self, _slice: &mut [u8]) {
        unimplemented!("host function")
    }
    pub fn to_bytes(&self) -> Bytes {
        unimplemented!("host function")
    }
}

impl PartialEq for String {
    fn eq(&self, _other: &Self) -> bool {
        unimplemented!("host function")
    }
}
impl Eq for String {}

#[derive(Clone, Debug)]
pub struct Bytes {
    _opaque: u64,
}

impl Bytes {
    pub fn new(_env: &Env) -> Self {
        unimplemented!("host function")
    }
    pub fn from_slice(_env: &Env, _slice: &[u8]) -> Self {
        unimplemented!("host function")
    }
    pub fn len(&self) -> u32 {
        unimplemented!("host function")
    }
    pub fn is_empty(&self) -> bool {
        unimplemented!("host function")
    }
    pub fn get(&self, _i: u32) -> Option<u8> {
        unimplemented!("host function")
    }
    pub fn set(&mut self, _i: u32, _v: u8) {
        unimplemented!("host function")
    }
    pub fn push_back(&mut self, _x: u8) {
        unimplemented!("host function")
    }
    pub fn append(&mut self, _other: &Bytes) {
        unimplemented!("host function")
    }
    pub fn extend_from_array<const N: usize>(&mut self, _array: &[u8; N]) {
        unimplemented!("host function")
    }
    pub fn to_string(&self) -> String {
        unimplemented!("host function")
    }
    pub fn slice(&self, _r: impl core::ops::RangeBounds<u32>) -> Self {
        unimplemented!("host function")
    }
}

impl PartialEq for Bytes {
    fn eq(&self, _other: &Self) -> bool {
        unimplemented!("host function")
    }
}
impl Eq for Bytes {}

#[derive(Clone, Debug)]
pub struct BytesN<const N: usize> {
    _opaque: u64,
}

impl<const N: usize> BytesN<N> {
    pub fn from_array(_env: &Env, _arr: &[u8; N]) -> Self {
        unimplemented!("host function")
    }
    pub fn to_array(&self) -> [u8; N] {
        unimplemented!("host function")
    }
    pub fn set(&mut self, _i: u32, _v: u8) {
        unimplemented!("host function")
    }
    pub fn copy_into_slice(&self, _slice: &mut [u8]) {
        unimplemented!("host function")
    }
}

impl<const N: usize> PartialEq for BytesN<N> {
    fn eq(&self, _other: &Self) -> bool {
        unimplemented!("host function")
    }
}
impl<const N: usize> Eq for BytesN<N> {}

impl<const N: usize> From<BytesN<N>> for Bytes {
    fn from(_b: BytesN<N>) -> Self {
        unimplemented!("host function")
    }
}

impl<const N: usize> From<&BytesN<N>> for Bytes {
    fn from(_b: &BytesN<N>) -> Self {
        unimplemented!("host function")
    }
}

pub mod xdr {
    use super::{Bytes, Env};

    pub trait ToXdr {
        fn to_xdr(self, env: &Env) -> Bytes;
    }

    impl<T> ToXdr for T {
        fn to_xdr(self, _env: &Env) -> Bytes {
            unimplemented!("host function")
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Val {
    _opaque: u64,
}

pub trait IntoVal<E, T> {
    fn into_val(&self, env: &E) -> T;
}

pub trait TryFromVal<E, V>: Sized {
    fn try_from_val(env: &E, v: &V) -> Result<Self, Error>;
}

impl<T: Clone> IntoVal<Env, Val> for T {
    fn into_val(&self, _env: &Env) -> Val {
        unimplemented!("host function")
    }
}

impl<const N: usize> IntoVal<Env, Bytes> for BytesN<N> {
    fn into_val(&self, _env: &Env) -> Bytes {
        self.into()
    }
}

impl<const N: usize> IntoVal<Env, BytesN<N>> for BytesN<N> {
    fn into_val(&self, _env: &Env) -> BytesN<N> {
        self.clone()
    }
}

impl<T: Clone> TryFromVal<Env, Val> for T {
    fn try_from_val(_env: &Env, _v: &Val) -> Result<Self, Error> {
        unimplemented!("host function")
    }
}

// ---------------------------------------------------------------------------
// Collections
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct Vec<T> {
    _opaque: core::marker::PhantomData<T>,
}

impl<T> Vec<T> {
    pub fn new(_env: &Env) -> Self {
        unimplemented!("host function")
    }
    pub fn len(&self) -> u32 {
        unimplemented!("host function")
    }
    pub fn is_empty(&self) -> bool {
        unimplemented!("host function")
    }
    pub fn get(&self, _i: u32) -> Option<T> {
        unimplemented!("host function")
    }
    pub fn set(&mut self, _i: u32, _v: T) {
        unimplemented!("host function")
    }
    pub fn remove(&mut self, _i: u32) -> Option<()> {
        unimplemented!("host function")
    }
    pub fn push_back(&mut self, _x: T) {
        unimplemented!("host function")
    }
    pub fn append(&mut self, _other: &Vec<T>) {
        unimplemented!("host function")
    }
    pub fn iter(&self) -> VecIter<T> {
        unimplemented!("host function")
    }
    pub fn contains(&self, _x: impl core::borrow::Borrow<T>) -> bool {
        unimplemented!("host function")
    }
    pub fn first_index_of(&self, _x: impl core::borrow::Borrow<T>) -> Option<u32> {
        unimplemented!("host function")
    }
}

impl<T> PartialEq for Vec<T> {
    fn eq(&self, _other: &Self) -> bool {
        unimplemented!("host function")
    }
}
impl<T> Eq for Vec<T> {}

pub struct VecIter<T> {
    _opaque: core::marker::PhantomData<T>,
}

impl<T> Iterator for VecIter<T> {
    type Item = T;
    fn next(&mut self) -> Option<T> {
        unimplemented!("host function")
    }
}

impl<T> IntoIterator for Vec<T> {
    type Item = T;
    type IntoIter = VecIter<T>;
    fn into_iter(self) -> VecIter<T> {
        unimplemented!("host function")
    }
}

impl<T> IntoIterator for &Vec<T> {
    type Item = T;
    type IntoIter = VecIter<T>;
    fn into_iter(self) -> VecIter<T> {
        unimplemented!("host function")
    }
}

#[derive(Clone, Debug)]
pub struct Map<K, V> {
    _opaque: core::marker::PhantomData<(K, V)>,
}

impl<K, V> Map<K, V> {
    pub fn new(_env: &Env) -> Self {
        unimplemented!("host function")
    }
    pub fn get(&self, _k: K) -> Option<V> {
        unimplemented!("host function")
    }
    pub fn set(&mut self, _k: K, _v: V) {
        unimplemented!("host function")
    }
    pub fn len(&self) -> u32 {
        unimplemented!("host function")
    }
    pub fn is_empty(&self) -> bool {
        unimplemented!("host function")
    }
    pub fn contains_key(&self, _k: K) -> bool {
        unimplemented!("host function")
    }
    pub fn remove(&mut self, _k: K) -> Option<()> {
        unimplemented!("host function")
    }
    pub fn keys(&self) -> Vec<K> {
        unimplemented!("host function")
    }
    pub fn iter(&self) -> VecIter<(K, V)> {
        unimplemented!("host function")
    }
}

impl<K, V> PartialEq for Map<K, V> {
    fn eq(&self, _other: &Self) -> bool {
        unimplemented!("host function")
    }
}
impl<K, V> Eq for Map<K, V> {}

impl<K, V> IntoIterator for Map<K, V> {
    type Item = (K, V);
    type IntoIter = VecIter<(K, V)>;
    fn into_iter(self) -> VecIter<(K, V)> {
        unimplemented!("host function")
    }
}

impl<K, V> IntoIterator for &Map<K, V> {
    type Item = (K, V);
    type IntoIter = VecIter<(K, V)>;
    fn into_iter(self) -> VecIter<(K, V)> {
        unimplemented!("host function")
    }
}

// ---------------------------------------------------------------------------
// Storage, Events, Ledger, Crypto, Env methods
// ---------------------------------------------------------------------------

pub mod storage {
    pub struct Storage {
        pub _opaque: u64,
    }
    pub struct Instance {
        pub _opaque: u64,
    }
    pub struct Persistent {
        pub _opaque: u64,
    }
    pub struct Temporary {
        pub _opaque: u64,
    }

    macro_rules! impl_bucket {
        ($bucket:ident) => {
            impl $bucket {
                pub fn has<K>(&self, _key: &K) -> bool {
                    unimplemented!("host function")
                }
                pub fn get<K, V>(&self, _key: &K) -> Option<V> {
                    unimplemented!("host function")
                }
                pub fn set<K, V>(&self, _key: &K, _val: &V) {
                    unimplemented!("host function")
                }
                pub fn set_mut<K, V>(&mut self, _key: &K, _val: &V) {
                    unimplemented!("host function")
                }
                pub fn remove<K>(&self, _key: &K) {
                    unimplemented!("host function")
                }
                pub fn remove_mut<K>(&mut self, _key: &K) {
                    unimplemented!("host function")
                }
                pub fn update<K, V>(&self, _key: &K, _f: impl FnOnce(Option<V>) -> V) -> V {
                    unimplemented!("host function")
                }
                pub fn try_update<K, V, E>(
                    &self,
                    _key: &K,
                    _f: impl FnOnce(Option<V>) -> Result<V, E>,
                ) -> Result<V, E> {
                    unimplemented!("host function")
                }
                pub fn extend_ttl(&self, _threshold: u32, _extend_to: u32) {
                    unimplemented!("host function")
                }
                pub fn extend_ttl_mut(&mut self, _threshold: u32, _extend_to: u32) {
                    unimplemented!("host function")
                }
                pub fn extend_ttl_with_limits(
                    &self,
                    _extend_to: u32,
                    _min_extension: u32,
                    _max_extension: u32,
                ) {
                    unimplemented!("host function")
                }
                pub fn extend_ttl_with_limits_mut(
                    &mut self,
                    _extend_to: u32,
                    _min_extension: u32,
                    _max_extension: u32,
                ) {
                    unimplemented!("host function")
                }
            }
        };
    }

    impl_bucket!(Instance);

    macro_rules! impl_keyed_bucket {
        ($bucket:ident) => {
            impl $bucket {
                pub fn has<K>(&self, _key: &K) -> bool {
                    unimplemented!("host function")
                }
                pub fn get<K, V>(&self, _key: &K) -> Option<V> {
                    unimplemented!("host function")
                }
                pub fn set<K, V>(&self, _key: &K, _val: &V) {
                    unimplemented!("host function")
                }
                pub fn set_mut<K, V>(&mut self, _key: &K, _val: &V) {
                    unimplemented!("host function")
                }
                pub fn remove<K>(&self, _key: &K) {
                    unimplemented!("host function")
                }
                pub fn remove_mut<K>(&mut self, _key: &K) {
                    unimplemented!("host function")
                }
                pub fn update<K, V>(&self, _key: &K, _f: impl FnOnce(Option<V>) -> V) -> V {
                    unimplemented!("host function")
                }
                pub fn try_update<K, V, E>(
                    &self,
                    _key: &K,
                    _f: impl FnOnce(Option<V>) -> Result<V, E>,
                ) -> Result<V, E> {
                    unimplemented!("host function")
                }
                pub fn extend_ttl<K>(&self, _key: &K, _threshold: u32, _extend_to: u32) {
                    unimplemented!("host function")
                }
                pub fn extend_ttl_mut<K>(&mut self, _key: &K, _threshold: u32, _extend_to: u32) {
                    unimplemented!("host function")
                }
            }
        };
    }

    impl_keyed_bucket!(Persistent);
    impl_keyed_bucket!(Temporary);

    impl Persistent {
        pub fn extend_ttl_with_limits<K>(
            &self,
            _key: &K,
            _extend_to: u32,
            _min_extension: u32,
            _max_extension: u32,
        ) {
            unimplemented!("host function")
        }
    }

    impl Storage {
        pub fn instance(&self) -> Instance {
            unimplemented!("host function")
        }
        pub fn persistent(&self) -> Persistent {
            unimplemented!("host function")
        }
        pub fn temporary(&self) -> Temporary {
            unimplemented!("host function")
        }
        pub fn max_ttl(&self) -> u32 {
            unimplemented!("host function")
        }
    }
}

pub mod events {
    use super::Val;
    pub struct Events {
        pub _opaque: u64,
    }
    impl Events {
        pub fn publish<T, D>(&self, _topics: T, _data: D) {
            unimplemented!("host function")
        }
        pub fn publish_mut<T, D>(&mut self, _topics: T, _data: D) {
            unimplemented!("host function")
        }
        pub fn publish_vals(&self, _topics: &[Val], _data: &Val) {
            unimplemented!("host function")
        }
        pub fn publish_event<E>(&self, _event: &E) {
            unimplemented!("host function")
        }
    }
}

pub mod prng {
    use super::{Bytes, BytesN, Env};

    pub struct Prng {
        pub _opaque: u64,
    }

    impl Prng {
        pub fn env(&self) -> &Env {
            unimplemented!("host function")
        }
        pub fn seed(&self, _seed: BytesN<32>) {
            unimplemented!("host function")
        }
        pub fn fill(&self, _bytes: &mut [u8]) {
            unimplemented!("host function")
        }
        pub fn gen<T>(&self) -> T {
            unimplemented!("host function")
        }
        pub fn gen_len(&self, _len: u32) -> Bytes {
            unimplemented!("host function")
        }
        pub fn gen_range<R>(&self, _range: R) -> u64 {
            unimplemented!("host function")
        }
        pub fn u64_in_range(&self, _range: impl core::ops::RangeBounds<u64>) -> u64 {
            unimplemented!("host function")
        }
        pub fn shuffle<T>(&self, _vec: &mut T) {
            unimplemented!("host function")
        }
    }
}

pub mod logs {
    use super::String;

    pub struct Logs {
        pub _opaque: u64,
    }

    impl Logs {
        pub fn add(&self, _msg: &'static str, _args: &[super::Val]) {
            unimplemented!("host function")
        }
        pub fn log(&self, _msg: String) {
            unimplemented!("host function")
        }
    }
}

pub mod ledger {
    use super::BytesN;
    pub struct Ledger {
        pub _opaque: u64,
    }
    impl Ledger {
        pub fn timestamp(&self) -> u64 {
            unimplemented!("host function")
        }
        pub fn sequence(&self) -> u32 {
            unimplemented!("host function")
        }
        pub fn protocol_version(&self) -> u32 {
            unimplemented!("host function")
        }
        pub fn network_id(&self) -> BytesN<32> {
            unimplemented!("host function")
        }
        pub fn max_live_until_ledger(&self) -> u32 {
            unimplemented!("host function")
        }
    }
}

pub mod crypto {
    use super::{Bytes, BytesN};
    pub struct Crypto {
        pub _opaque: u64,
    }
    impl Crypto {
        pub fn sha256(&self, _data: &Bytes) -> BytesN<32> {
            unimplemented!("host function")
        }
        pub fn keccak256(&self, _data: &Bytes) -> BytesN<32> {
            unimplemented!("host function")
        }
        pub fn ed25519_verify(&self, _pk: &BytesN<32>, _msg: &Bytes, _sig: &BytesN<64>) {
            unimplemented!("host function")
        }
        pub fn secp256k1_recover(&self, _digest: &BytesN<32>, _sig: &BytesN<64>, _rid: u32) -> BytesN<65> {
            unimplemented!("host function")
        }
        pub fn secp256r1_verify(&self, _pk: &BytesN<65>, _digest: &BytesN<32>, _sig: &BytesN<64>) {
            unimplemented!("host function")
        }
    }
}

pub mod deploy {
    use super::{Address, Bytes, BytesN, ContractExecutable, Env, IntoVal};

    pub struct Deployer {
        pub _opaque: u64,
    }

    pub struct DeployerWithAddress {
        pub _opaque: u64,
    }

    pub struct DeployerWithAsset {
        pub _opaque: u64,
    }

    impl Deployer {
        pub fn env(&self) -> &Env {
            unimplemented!("host function")
        }
        pub fn with_current_contract(&self, _salt: BytesN<32>) -> DeployerWithAddress {
            unimplemented!("host function")
        }
        pub fn with_address(&self, _address: Address, _salt: BytesN<32>) -> DeployerWithAddress {
            unimplemented!("host function")
        }
        pub fn with_stellar_asset(&self, _serialized_asset: Bytes) -> DeployerWithAsset {
            unimplemented!("host function")
        }
        pub fn upload_contract_wasm(&self, _contract_wasm: Bytes) -> BytesN<32> {
            unimplemented!("host function")
        }
        pub fn update_current_contract(&self, _executable: ContractExecutable) {
            unimplemented!("host function")
        }
        pub fn update_current_contract_wasm(&self, _wasm_hash: BytesN<32>) {
            unimplemented!("host function")
        }
        pub fn extend_ttl(&self, _contract_address: Address, _threshold: u32, _extend_to: u32) {
            unimplemented!("host function")
        }
        pub fn extend_ttl_for_contract_instance(
            &self,
            _contract_address: Address,
            _threshold: u32,
            _extend_to: u32,
        ) {
            unimplemented!("host function")
        }
        pub fn extend_ttl_for_code(
            &self,
            _contract_address: Address,
            _threshold: u32,
            _extend_to: u32,
        ) {
            unimplemented!("host function")
        }
        pub fn extend_ttl_with_limits(
            &self,
            _contract_address: Address,
            _extend_to: u32,
            _min_extension: u32,
            _max_extension: u32,
        ) {
            unimplemented!("host function")
        }
        pub fn extend_ttl_for_contract_instance_with_limits(
            &self,
            _contract_address: Address,
            _extend_to: u32,
            _min_extension: u32,
            _max_extension: u32,
        ) {
            unimplemented!("host function")
        }
        pub fn extend_ttl_for_code_with_limits(
            &self,
            _contract_address: Address,
            _extend_to: u32,
            _min_extension: u32,
            _max_extension: u32,
        ) {
            unimplemented!("host function")
        }
    }

    impl DeployerWithAddress {
        pub fn deployed_address(&self) -> Address {
            unimplemented!("host function")
        }
        pub fn deploy<A>(&self, _wasm_hash: impl IntoVal<Env, BytesN<32>>, _args: A) -> Address {
            unimplemented!("host function")
        }
        pub fn deploy_contract<A>(&self, _executable: ContractExecutable, _args: A) -> Address {
            unimplemented!("host function")
        }
        pub fn deploy_v2<A>(&self, _wasm_hash: impl IntoVal<Env, BytesN<32>>, _args: A) -> Address {
            unimplemented!("host function")
        }
    }

    impl DeployerWithAsset {
        pub fn deployed_address(&self) -> Address {
            unimplemented!("host function")
        }
        pub fn deploy(&self) -> Address {
            unimplemented!("host function")
        }
    }
}

pub use deploy::{Deployer, DeployerWithAddress, DeployerWithAsset};

impl Env {
    pub fn deployer(&self) -> deploy::Deployer {
        unimplemented!("host function")
    }
    pub fn update_current_contract(&mut self, _executable: ContractExecutable) {
        unimplemented!("host function")
    }
    pub fn storage(&self) -> storage::Storage {
        unimplemented!("host function")
    }
    pub fn events(&self) -> events::Events {
        unimplemented!("host function")
    }
    pub fn ledger(&self) -> ledger::Ledger {
        unimplemented!("host function")
    }
    pub fn crypto(&self) -> crypto::Crypto {
        unimplemented!("host function")
    }
    pub fn prng(&self) -> prng::Prng {
        unimplemented!("host function")
    }
    pub fn logs(&self) -> logs::Logs {
        unimplemented!("host function")
    }
    pub fn current_contract_address(&self) -> Address {
        unimplemented!("host function")
    }
    pub fn invoke_contract<T>(&self, _contract: &Address, _func: &Symbol, _args: Vec<Val>) -> T {
        unimplemented!("host function")
    }
    pub fn try_invoke_contract<T, E>(
        &self,
        _contract: &Address,
        _func: &Symbol,
        _args: Vec<Val>,
    ) -> Result<Result<T, ConversionError>, Result<E, InvokeError>> {
        unimplemented!("host function")
    }
    pub fn invoke_contract_mut<T>(
        &mut self,
        _contract: &Address,
        _func: &Symbol,
        _args: Vec<Val>,
    ) -> T {
        unimplemented!("host function")
    }
    pub fn try_invoke_contract_mut<T, E>(
        &mut self,
        _contract: &Address,
        _func: &Symbol,
        _args: Vec<Val>,
    ) -> Result<Result<T, ConversionError>, Result<E, InvokeError>> {
        unimplemented!("host function")
    }

    // Stateful `&mut Env` direct host operations for Aeneas extraction:
    pub fn require_auth(&mut self, _addr: &Address) {
        unimplemented!("host function")
    }
    pub fn publish_u32_event(&mut self, _topic: &Symbol, _value: u32) {
        unimplemented!("host function")
    }
    pub fn require_auth_for_args(&mut self, _addr: &Address, _args: Vec<Val>) {
        unimplemented!("host function")
    }
    pub fn storage_instance_has<K>(&self, _key: &K) -> bool {
        unimplemented!("host function")
    }
    pub fn storage_instance_get<K, V>(&self, _key: &K) -> Option<V> {
        unimplemented!("host function")
    }
    pub fn storage_instance_set<K, V>(&mut self, _key: &K, _val: &V) {
        unimplemented!("host function")
    }
    pub fn storage_instance_remove<K>(&mut self, _key: &K) {
        unimplemented!("host function")
    }
    pub fn storage_persistent_has<K>(&self, _key: &K) -> bool {
        unimplemented!("host function")
    }
    pub fn storage_persistent_get<K, V>(&self, _key: &K) -> Option<V> {
        unimplemented!("host function")
    }
    pub fn storage_persistent_set<K, V>(&mut self, _key: &K, _val: &V) {
        unimplemented!("host function")
    }
    pub fn storage_persistent_remove<K>(&mut self, _key: &K) {
        unimplemented!("host function")
    }
    pub fn storage_temporary_has<K>(&self, _key: &K) -> bool {
        unimplemented!("host function")
    }
    pub fn storage_temporary_get<K, V>(&self, _key: &K) -> Option<V> {
        unimplemented!("host function")
    }
    pub fn storage_temporary_set<K, V>(&mut self, _key: &K, _val: &V) {
        unimplemented!("host function")
    }
    pub fn storage_temporary_remove<K>(&mut self, _key: &K) {
        unimplemented!("host function")
    }
    pub fn storage_extend_ttl<K>(&mut self, _key: &K, _threshold: u32, _extend_to: u32) {
        unimplemented!("host function")
    }
    pub fn storage_extend_instance_ttl(&mut self, _threshold: u32, _extend_to: u32) {
        unimplemented!("host function")
    }
    pub fn emit_event<T, D>(&mut self, _topics: T, _data: D) {
        unimplemented!("host function")
    }
}

pub mod token {
    use super::{Address, ConversionError, Env, Error, InvokeError, MuxedAddress, String};

    macro_rules! client_methods {
        () => {
            pub fn balance(&self, _id: &Address) -> i128 {
                unimplemented!("host function")
            }
            pub fn allowance(&self, _from: &Address, _spender: &Address) -> i128 {
                unimplemented!("host function")
            }
            pub fn transfer(&self, _from: &Address, _to: impl Into<MuxedAddress>, _amount: &i128) {
                unimplemented!("host function")
            }
            pub fn try_transfer(
                &self,
                _from: &Address,
                _to: impl Into<MuxedAddress>,
                _amount: &i128,
            ) -> Result<Result<(), ConversionError>, Result<Error, InvokeError>> {
                unimplemented!("host function")
            }
            pub fn transfer_from(
                &self,
                _spender: &Address,
                _from: &Address,
                _to: &Address,
                _amount: &i128,
            ) {
                unimplemented!("host function")
            }
            pub fn approve(&self, _from: &Address, _spender: &Address, _amount: &i128, _live_until: &u32) {
                unimplemented!("host function")
            }
            pub fn burn(&self, _from: &Address, _amount: &i128) {
                unimplemented!("host function")
            }
            pub fn burn_from(&self, _spender: &Address, _from: &Address, _amount: &i128) {
                unimplemented!("host function")
            }
            pub fn decimals(&self) -> u32 {
                unimplemented!("host function")
            }
            pub fn name(&self) -> String {
                unimplemented!("host function")
            }
            pub fn symbol(&self) -> String {
                unimplemented!("host function")
            }
        };
    }

    pub struct Client<'a> {
        _env: &'a Env,
        _addr: Address,
    }

    pub type TokenClient<'a> = Client<'a>;

    impl<'a> Client<'a> {
        pub fn new(env: &'a Env, address: &Address) -> Self {
            Client { _env: env, _addr: address.clone() }
        }
        client_methods!();
    }

    pub struct StellarAssetClient<'a> {
        _env: &'a Env,
        _addr: Address,
    }

    impl<'a> StellarAssetClient<'a> {
        pub fn new(env: &'a Env, address: &Address) -> Self {
            StellarAssetClient { _env: env, _addr: address.clone() }
        }
        client_methods!();
        pub fn set_admin(&self, _new_admin: &Address) {
            unimplemented!("host function")
        }
        pub fn admin(&self) -> Address {
            unimplemented!("host function")
        }
        pub fn set_authorized(&self, _id: &Address, _authorize: &bool) {
            unimplemented!("host function")
        }
        pub fn authorized(&self, _id: &Address) -> bool {
            unimplemented!("host function")
        }
        pub fn mint(&self, _to: &Address, _amount: &i128) {
            unimplemented!("host function")
        }
        pub fn try_mint(
            &self,
            _to: &Address,
            _amount: &i128,
        ) -> Result<Result<(), ConversionError>, Result<Error, InvokeError>> {
            unimplemented!("host function")
        }
        pub fn clawback(&self, _from: &Address, _amount: &i128) {
            unimplemented!("host function")
        }
        pub fn trust(&self, _addr: &Address) {
            unimplemented!("host function")
        }
    }

    macro_rules! stateful_client_methods {
        () => {
            pub fn balance(&mut self, _env: &mut Env, _id: &Address) -> i128 {
                unimplemented!("host function")
            }
            pub fn allowance(&mut self, _env: &mut Env, _from: &Address, _spender: &Address) -> i128 {
                unimplemented!("host function")
            }
            pub fn transfer(&mut self, _env: &mut Env, _from: &Address, _to: impl Into<MuxedAddress>, _amount: i128) {
                unimplemented!("host function")
            }
            pub fn transfer_mut(&mut self, _env: &mut Env, _from: &Address, _to: impl Into<MuxedAddress>, _amount: i128) {
                unimplemented!("host function")
            }
            pub fn try_transfer(
                &mut self,
                _env: &mut Env,
                _from: &Address,
                _to: impl Into<MuxedAddress>,
                _amount: i128,
            ) -> Result<Result<(), ConversionError>, Result<Error, InvokeError>> {
                unimplemented!("host function")
            }
            pub fn try_transfer_mut(
                &mut self,
                _env: &mut Env,
                _from: &Address,
                _to: impl Into<MuxedAddress>,
                _amount: i128,
            ) -> Result<Result<(), ConversionError>, Result<Error, InvokeError>> {
                unimplemented!("host function")
            }
            pub fn transfer_from(
                &mut self,
                _env: &mut Env,
                _spender: &Address,
                _from: &Address,
                _to: &Address,
                _amount: i128,
            ) {
                unimplemented!("host function")
            }
            pub fn approve(
                &mut self,
                _env: &mut Env,
                _from: &Address,
                _spender: &Address,
                _amount: i128,
                _live_until: &u32,
            ) {
                unimplemented!("host function")
            }
            pub fn approve_mut(
                &mut self,
                _env: &mut Env,
                _from: &Address,
                _spender: &Address,
                _amount: i128,
                _live_until: &u32,
            ) {
                unimplemented!("host function")
            }
        };
    }

    /// Stateful `&mut Env` SEP-41 / SAC client for Aeneas entrypoint extraction.
    pub struct ClientMut {
        _token: Address,
    }

    impl ClientMut {
        pub fn new(_env: &Env, address: &Address) -> Self {
            ClientMut { _token: address.clone() }
        }
        stateful_client_methods!();
        pub fn mint(&mut self, _env: &mut Env, _to: &Address, _amount: i128) {
            unimplemented!("host function")
        }
        pub fn burn(&mut self, _env: &mut Env, _from: &Address, _amount: i128) {
            unimplemented!("host function")
        }
        pub fn burn_from(
            &mut self,
            _env: &mut Env,
            _spender: &Address,
            _from: &Address,
            _amount: i128,
        ) {
            unimplemented!("host function")
        }
        pub fn decimals(&mut self, _env: &mut Env) -> u32 {
            unimplemented!("host function")
        }
        pub fn name(&mut self, _env: &mut Env) -> String {
            unimplemented!("host function")
        }
        pub fn symbol(&mut self, _env: &mut Env) -> String {
            unimplemented!("host function")
        }
    }

    /// Stateful `&mut Env` Stellar Asset admin client for Aeneas entrypoint extraction.
    pub struct StellarAssetClientMut {
        _token: Address,
    }

    impl StellarAssetClientMut {
        pub fn new(_env: &Env, address: &Address) -> Self {
            StellarAssetClientMut { _token: address.clone() }
        }
        stateful_client_methods!();
        pub fn burn(&mut self, _env: &mut Env, _from: &Address, _amount: i128) {
            unimplemented!("host function")
        }
        pub fn burn_from(
            &mut self,
            _env: &mut Env,
            _spender: &Address,
            _from: &Address,
            _amount: i128,
        ) {
            unimplemented!("host function")
        }
        pub fn set_admin(&mut self, _env: &mut Env, _new_admin: &Address) {
            unimplemented!("host function")
        }
        pub fn admin(&mut self, _env: &mut Env) -> Address {
            unimplemented!("host function")
        }
        pub fn set_authorized(&mut self, _env: &mut Env, _id: &Address, _authorize: &bool) {
            unimplemented!("host function")
        }
        pub fn authorized(&mut self, _env: &mut Env, _id: &Address) -> bool {
            unimplemented!("host function")
        }
        pub fn mint(&mut self, _env: &mut Env, _to: &Address, _amount: i128) {
            unimplemented!("host function")
        }
        pub fn try_mint(
            &mut self,
            _env: &mut Env,
            _to: &Address,
            _amount: i128,
        ) -> Result<Result<(), ConversionError>, Result<Error, InvokeError>> {
            unimplemented!("host function")
        }
        pub fn clawback(&mut self, _env: &mut Env, _from: &Address, _amount: i128) {
            unimplemented!("host function")
        }
        pub fn trust(&mut self, _env: &mut Env, _addr: &Address) {
            unimplemented!("host function")
        }
    }
}

// Collection externals. Keep these after the original declarations so existing
// extracted projects retain stable line references. See CollectionExternals.lean.
impl<T> Vec<T> {
    pub fn get_unchecked(&self, _i: u32) -> T {
        unimplemented!("host function")
    }
    pub fn first(&self) -> Option<T> {
        unimplemented!("host function")
    }
    pub fn first_unchecked(&self) -> T {
        unimplemented!("host function")
    }
    pub fn last(&self) -> Option<T> {
        unimplemented!("host function")
    }
    pub fn last_unchecked(&self) -> T {
        unimplemented!("host function")
    }
    pub fn remove_unchecked(&mut self, _i: u32) {
        unimplemented!("host function")
    }
    pub fn pop_back(&mut self) -> Option<T> {
        unimplemented!("host function")
    }
    pub fn pop_back_unchecked(&mut self) -> T {
        unimplemented!("host function")
    }
    pub fn insert(&mut self, _i: u32, _value: T) {
        unimplemented!("host function")
    }
    pub fn extend_from_slice(&mut self, _items: &[T]) {
        unimplemented!("host function")
    }
    pub fn from_array<const N: usize>(_env: &Env, _items: [T; N]) -> Self {
        unimplemented!("host function")
    }
    pub fn from_slice(_env: &Env, _items: &[T]) -> Self {
        unimplemented!("host function")
    }
    pub fn extend_from_array<const N: usize>(&mut self, _items: [T; N]) {
        unimplemented!("host function")
    }
    pub fn push_front(&mut self, _value: T) {
        unimplemented!("host function")
    }
    pub fn pop_front(&mut self) -> Option<T> {
        unimplemented!("host function")
    }
    pub fn pop_front_unchecked(&mut self) -> T {
        unimplemented!("host function")
    }
}
impl Bytes {
    pub fn get_unchecked(&self, _i: u32) -> u8 {
        unimplemented!("host function")
    }
    pub fn first(&self) -> Option<u8> {
        unimplemented!("host function")
    }
    pub fn first_unchecked(&self) -> u8 {
        unimplemented!("host function")
    }
    pub fn last(&self) -> Option<u8> {
        unimplemented!("host function")
    }
    pub fn last_unchecked(&self) -> u8 {
        unimplemented!("host function")
    }
    pub fn remove_unchecked(&mut self, _i: u32) {
        unimplemented!("host function")
    }
    pub fn pop_back(&mut self) -> Option<u8> {
        unimplemented!("host function")
    }
    pub fn pop_back_unchecked(&mut self) -> u8 {
        unimplemented!("host function")
    }
    pub fn insert(&mut self, _i: u32, _value: u8) {
        unimplemented!("host function")
    }
    pub fn extend_from_slice(&mut self, _items: &[u8]) {
        unimplemented!("host function")
    }
    pub fn from_array<const N: usize>(_env: &Env, _items: &[u8; N]) -> Self {
        unimplemented!("host function")
    }
    pub fn remove(&mut self, _i: u32) -> Option<()> {
        unimplemented!("host function")
    }
    pub fn insert_from_bytes(&mut self, _i: u32, _bytes: Bytes) {
        unimplemented!("host function")
    }
    pub fn insert_from_array<const N: usize>(&mut self, _i: u32, _array: &[u8; N]) {
        unimplemented!("host function")
    }
    pub fn insert_from_slice(&mut self, _i: u32, _slice: &[u8]) {
        unimplemented!("host function")
    }
}
impl<const N: usize> BytesN<N> {
    pub fn get_unchecked(&self, _i: u32) -> u8 {
        unimplemented!("host function")
    }
    pub fn first(&self) -> Option<u8> {
        unimplemented!("host function")
    }
    pub fn first_unchecked(&self) -> u8 {
        unimplemented!("host function")
    }
    pub fn last(&self) -> Option<u8> {
        unimplemented!("host function")
    }
    pub fn last_unchecked(&self) -> u8 {
        unimplemented!("host function")
    }
    pub fn get(&self, _i: u32) -> Option<u8> {
        unimplemented!("host function")
    }
    pub fn len(&self) -> u32 {
        unimplemented!("host function")
    }
    pub fn is_empty(&self) -> bool {
        unimplemented!("host function")
    }
    pub fn as_bytes(&self) -> &Bytes {
        unimplemented!("host function")
    }
    pub fn to_bytes(&self) -> Bytes {
        unimplemented!("host function")
    }
    pub fn into_bytes(self) -> Bytes {
        unimplemented!("host function")
    }
}
impl<K, V> Map<K, V> {
    pub fn values(&self) -> Vec<V> {
        unimplemented!("host function")
    }
}

// ---------------------------------------------------------------------------
// Additions requested by downstream extractions. Appended so existing extracted
// projects keep stable line references.
// ---------------------------------------------------------------------------

/// `IntoVal<Env, Vec<Val>>` for argument tuples (`(a, b, c).into_val(&env)`), as used to build
/// `invoke_contract` / `require_auth_for_args` argument vectors. The SDK's per-element
/// `IntoVal<Env, Val>` bounds are omitted, like the shim's other conversion constraints.
macro_rules! impl_tuple_into_vec_val {
    ($($name:ident),+) => {
        impl<$($name),+> IntoVal<Env, Vec<Val>> for ($($name,)+) {
            fn into_val(&self, _env: &Env) -> Vec<Val> {
                unimplemented!("host function")
            }
        }
    };
}

impl IntoVal<Env, Vec<Val>> for () {
    fn into_val(&self, _env: &Env) -> Vec<Val> {
        unimplemented!("host function")
    }
}
impl_tuple_into_vec_val!(T0);
impl_tuple_into_vec_val!(T0, T1);
impl_tuple_into_vec_val!(T0, T1, T2);
impl_tuple_into_vec_val!(T0, T1, T2, T3);
impl_tuple_into_vec_val!(T0, T1, T2, T3, T4);
impl_tuple_into_vec_val!(T0, T1, T2, T3, T4, T5);
impl_tuple_into_vec_val!(T0, T1, T2, T3, T4, T5, T6);
impl_tuple_into_vec_val!(T0, T1, T2, T3, T4, T5, T6, T7);
impl_tuple_into_vec_val!(T0, T1, T2, T3, T4, T5, T6, T7, T8);
impl_tuple_into_vec_val!(T0, T1, T2, T3, T4, T5, T6, T7, T8, T9);
impl_tuple_into_vec_val!(T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10);
impl_tuple_into_vec_val!(T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11);
impl_tuple_into_vec_val!(T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12);

/// `soroban_sdk::auth`: invoker-contract authorization entries for
/// `Env::authorize_as_current_contract`.
pub mod auth {
    use super::{Address, Symbol, Val, Vec};

    #[derive(Clone, Debug)]
    pub struct ContractContext {
        pub contract: Address,
        pub fn_name: Symbol,
        pub args: Vec<Val>,
    }

    #[derive(Clone, Debug)]
    pub struct SubContractInvocation {
        pub context: ContractContext,
        pub sub_invocations: Vec<InvokerContractAuthEntry>,
    }

    #[derive(Clone, Debug)]
    pub enum InvokerContractAuthEntry {
        Contract(SubContractInvocation),
    }
}

impl Env {
    pub fn authorize_as_current_contract(&self, _auth_entries: Vec<auth::InvokerContractAuthEntry>) {
        unimplemented!("host function")
    }
    /// Stateful Aeneas-friendly variant threading `&mut Env` directly.
    pub fn authorize_as_current_contract_mut(
        &mut self,
        _auth_entries: Vec<auth::InvokerContractAuthEntry>,
    ) {
        unimplemented!("host function")
    }
}

impl<'a> token::StellarAssetClient<'a> {
    pub fn try_trust(
        &self,
        _addr: &Address,
    ) -> Result<Result<(), ConversionError>, Result<Error, InvokeError>> {
        unimplemented!("host function")
    }
}

impl token::StellarAssetClientMut {
    pub fn try_trust(
        &mut self,
        _env: &mut Env,
        _addr: &Address,
    ) -> Result<Result<(), ConversionError>, Result<Error, InvokeError>> {
        unimplemented!("host function")
    }
}

impl<K, V> Map<K, V> {
    /// Traps when `k` is absent.
    pub fn get_unchecked(&self, _k: K) -> V {
        unimplemented!("host function")
    }
}

impl<K, V> Map<K, V> {
    /// The environment the map belongs to (`soroban_sdk::Map::env`).
    pub fn env(&self) -> &Env {
        unimplemented!("host function")
    }
}

impl Bytes {
    /// Copies every byte into `slice`; traps unless `slice.len() == self.len()`
    /// (`soroban_sdk::Bytes::copy_into_slice`).
    pub fn copy_into_slice(&self, _slice: &mut [u8]) {
        unimplemented!("host function")
    }
}

pub use soroban_sdk_aeneas_macros::{
    contractimpl_trait_default_fns_not_overridden, contractimport,
};
