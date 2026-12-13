// Replay a finite sequence on the compiled Soroban guest. Inspect committed storage.
use share_accounting::AccountingClient;
use soroban_sdk::{contracttype, testutils::Address as _, Address, Env, Map};

const WASM: &[u8] = include_bytes!("../target/wasm32v1-none/release/share_accounting.wasm");

#[contracttype]
enum DataKey {
    TotalShares,
    Balances,
}

#[test]
fn accounting_sequence() {
    let env = Env::default();
    let contract = env.register(WASM, ());
    let client = AccountingClient::new(&env, &contract);
    let alice = Address::generate(&env);
    let bob = Address::generate(&env);
    let check = |a: u128, b: u128| {
        env.as_contract(&contract, || {
            let store = env.storage().persistent();
            let total: u128 = store.get(&DataKey::TotalShares).unwrap();
            let balances: Map<Address, u128> = store.get(&DataKey::Balances).unwrap();
            assert_eq!(balances.get(alice.clone()).unwrap_or(0), a);
            assert_eq!(balances.get(bob.clone()).unwrap_or(0), b);
            assert_eq!(total, a + b);
            assert_eq!(total, balances.values().iter().sum::<u128>());
        });
    };
    client.initialize();
    check(0, 0);
    client.deposit(&alice, &50);
    check(50, 0);
    client.deposit(&bob, &10);
    check(50, 10);
    client.transfer(&alice, &bob, &15);
    check(35, 25);
    client.transfer(&alice, &alice, &7);
    check(35, 25);
    client.withdraw(&bob, &10);
    check(35, 15);
}
