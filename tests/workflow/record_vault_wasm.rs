use record_vault::{Key, Position, VaultClient};
use soroban_sdk::{testutils::Address as _, token, Address, Env, Map};
const WASM: &[u8] = include_bytes!("../target/wasm32v1-none/release/record_vault.wasm");

#[test]
fn reconcile_mixed_history() {
    let e = Env::default();
    e.mock_all_auths();
    let controller = Address::generate(&e);
    let user = Address::generate(&e);
    let a = e
        .register_stellar_asset_contract_v2(controller.clone())
        .address();
    let b = e
        .register_stellar_asset_contract_v2(controller.clone())
        .address();
    let pool = e.register(WASM, (&a, &b, &controller));
    let client = VaultClient::new(&e, &pool);
    for asset in [&a, &b] {
        token::StellarAssetClient::new(&e, asset).mint(&user, &200);
    }
    let check = |expected: [(i128, u32); 2]| {
        let records: Map<Address, Position> = e.as_contract(&pool, || {
            e.storage().persistent().get(&Key::Records).unwrap()
        });
        assert_eq!(records.len(), 2);
        for (asset, (qty, epoch)) in [&a, &b].into_iter().zip(expected) {
            let item = records.get(asset.clone()).unwrap();
            let external = token::Client::new(&e, asset);
            assert_eq!((item.amount, item.epoch), (qty, epoch));
            assert_eq!(item.amount, external.balance(&pool));
            assert_eq!(external.balance(&user) + external.balance(&pool), 200);
        }
    };
    check([(0, 0), (0, 0)]);
    assert_eq!(client.deposit(&a, &user, &30), 30);
    check([(30, 0), (0, 0)]);
    client.checkpoint(&a, &7);
    check([(30, 7), (0, 0)]);
    assert_eq!(client.deposit(&b, &user, &50), 50);
    check([(30, 7), (50, 0)]);
    assert_eq!(client.set_limit(&10), 10);
    check([(30, 7), (50, 0)]);
    assert_eq!(client.withdraw(&a, &12, &user), 18);
    check([(18, 7), (50, 0)]);
    assert!(client.try_withdraw(&b, &51, &user).is_err());
    check([(18, 7), (50, 0)]);
    assert_eq!(client.deposit(&a, &user, &2), 20);
    check([(20, 7), (50, 0)]);
}
