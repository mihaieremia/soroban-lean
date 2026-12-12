#![cfg(feature = "wasm-regression")]
use quota_policy::QuotaClient;
use soroban_sdk::Env;
#[test]
fn quota() {
    let env = Env::default();
    let wasm = include_bytes!("../target/wasm32v1-none/release/quota_policy.wasm");
    let id = env.register(&wasm[..], ());
    let client = QuotaClient::new(&env, &id);
    assert_eq!(client.allowed(&7, &3), 3);
    assert_eq!(client.allowed(&3, &7), 3);
}
