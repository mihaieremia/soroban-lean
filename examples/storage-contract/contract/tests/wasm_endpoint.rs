#![cfg(feature = "wasm-regression")]

use soroban_sdk::Env;
use storage_contract::LimitContractClient;

const WASM: &[u8] = include_bytes!("../target/wasm32v1-none/release/storage_contract.wasm");

#[test]
fn two_wasm_calls_read_committed_limit() {
    let env = Env::default();
    let id = env.register(WASM, ());
    let client = LimitContractClient::new(&env, &id);
    assert_eq!(client.get_limit(), None);
    client.set_limit(&10);
    assert_eq!(client.get_limit(), Some(10));
    client.set_limit(&20);
    assert_eq!(client.get_limit(), Some(20));
}
