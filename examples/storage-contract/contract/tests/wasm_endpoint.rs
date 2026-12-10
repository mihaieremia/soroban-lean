#![cfg(feature = "wasm-regression")]

use soroban_sdk::{
    symbol_short,
    testutils::{Address as _, Events as _},
    vec, Address, Env, IntoVal,
};
use std::{env as process_env, fs};
use storage_contract::LimitContractClient;

const WASM: &[u8] = include_bytes!("../target/wasm32v1-none/release/storage_contract.wasm");

#[test]
fn wasm_announcement_requires_auth_and_emits_the_value() {
    let env = Env::default();
    let id = env.register(WASM, ());
    let client = LimitContractClient::new(&env, &id);
    let author = Address::generate(&env);
    assert!(client.try_announce_limit(&author, &10).is_err());
    assert!(env.events().all().events().is_empty());

    env.mock_all_auths();
    client.announce_limit(&author, &10);
    let topic = symbol_short!("LIMIT").into_val(&env);
    assert_eq!(
        env.events().all(),
        vec![&env, (id, vec![&env, topic], 10u32.into_val(&env))]
    );
}

#[test]
fn two_wasm_calls_read_committed_limit() {
    let env = Env::default();
    let id = env.register(WASM, ());
    let client = LimitContractClient::new(&env, &id);
    let before = client.get_limit();
    assert_eq!(before, None);
    let first = 10;
    client.set_limit(&first);
    let after_first = client.get_limit();
    assert_eq!(after_first, Some(first));
    let second = 20;
    client.set_limit(&second);
    let after_second = client.get_limit();
    assert_eq!(after_second, Some(second));

    if let Some(path) = process_env::var_os("SRBL_WASM_TRACE") {
        let json_value =
            |value: Option<u32>| value.map_or_else(|| "null".to_owned(), |value| value.to_string());
        let trace = format!(
            r#"[
  {{"endpoint":"get_limit","args":[],"result":{before}}},
  {{"endpoint":"set_limit","args":[{first}],"result":null}},
  {{"endpoint":"get_limit","args":[],"result":{after_first}}},
  {{"endpoint":"set_limit","args":[{second}],"result":null}},
  {{"endpoint":"get_limit","args":[],"result":{after_second}}}
]"#,
            before = json_value(before),
            after_first = json_value(after_first),
            after_second = json_value(after_second),
        );
        fs::write(path, trace).expect("write the observed Wasm calls for srbl");
    }
}
