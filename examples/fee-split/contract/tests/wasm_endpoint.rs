#![cfg(feature = "wasm-regression")]

use fee_split_contract::FeeSplitContractClient;
use soroban_sdk::Env;

const WASM: &[u8] = include_bytes!("../target/wasm32v1-none/release/fee_split_contract.wasm");

#[test]
fn wasm_endpoint_returns_conserved_split() {
    let env = Env::default();
    let id = env.register(WASM, ());
    let client = FeeSplitContractClient::new(&env, &id);
    assert_eq!(client.split(&100, &20), (80, 20));
    assert_eq!(client.split(&100, &120), (0, 100));
    assert_eq!(client.split(&0, &5), (0, 0));
}
