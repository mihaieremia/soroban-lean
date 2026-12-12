#![cfg(feature = "wasm-regression")]

use soroban_sdk::Env;
use vault_quote_contract::VaultQuoteClient;

const WASM: &[u8] = include_bytes!("../target/wasm32v1-none/release/vault_quote_contract.wasm");

#[test]
fn preview_extremes() {
    let env = Env::default();
    let id = env.register(WASM, ());
    let client = VaultQuoteClient::new(&env, &id);
    assert_eq!(client.quote(&5, &6, &2), 2);
    assert_eq!(client.quote(&0, &0, &0), 0);
    assert_eq!(client.quote(&u32::MAX, &0, &u32::MAX), (u32::MAX as u64) << 32);
    assert_eq!(client.quote(&1, &u32::MAX, &0), 0);
}
