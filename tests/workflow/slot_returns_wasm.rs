// Observe the same committed fields after creation, updates and rolled-back calls.
use slot_returns::BoundsClient;
use soroban_sdk::{contracttype, Env};

const WASM: &[u8] = include_bytes!("../target/wasm32v1-none/release/slot_returns.wasm");

#[contracttype]
enum Slot {
    Lower,
    Upper,
}

#[test]
fn interval_and_frame() {
    let env = Env::default();
    let contract = env.register(WASM, ());
    let bounds = BoundsClient::new(&env, &contract);
    let read = || -> (u32, u64) {
        env.as_contract(&contract, || {
            let store = env.storage().persistent();
            (
                store.get(&Slot::Lower).unwrap(),
                store.get(&Slot::Upper).unwrap(),
            )
        })
    };
    assert_eq!(read(), (10, 20));
    assert_eq!(bounds.decrease(&2), (10, 8));
    assert_eq!(read(), (8, 20));
    assert_eq!(bounds.increase(&5), 25);
    assert_eq!(read(), (8, 25));
    assert!(bounds.try_decrease(&9).is_err());
    assert_eq!(read(), (8, 25));
    assert!(bounds.try_increase(&u64::MAX).is_err());
    assert_eq!(read(), (8, 25));
}
