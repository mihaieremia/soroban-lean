#![cfg(feature = "wasm-regression")]
use percentage_fee::PaymentClient;
use soroban_sdk::Env;

#[test]
fn quote() {
    let env = Env::default();
    let wasm = include_bytes!("../target/wasm32v1-none/release/percentage_fee.wasm");
    let id = env.register(&wasm[..], ());
    let client = PaymentClient::new(&env, &id);
    assert_eq!(client.quote(&100, &500), (95, 5));
    assert_eq!(client.quote(&100, &0), (100, 0));
}
