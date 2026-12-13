use soroban_sdk::{
    symbol_short,
    testutils::{Address as _, MockAuth, MockAuthInvoke},
    Address, Env, Error, IntoVal,
};
use transfer_contract::TransferClient;

const WASM: &[u8] = include_bytes!(concat!(
    env!("TRANSFER_WASM_DIR"),
    "/transfer_contract.wasm"
));
const HOOK: &[u8] = include_bytes!(concat!(env!("TRANSFER_WASM_DIR"), "/transfer_hook.wasm"));

#[test]
fn transfer_frames() {
    let env = Env::default();
    let a = Address::generate(&env);
    let b = Address::generate(&env);
    let c = Address::generate(&env);
    let new = Address::generate(&env);
    let transfer = env.register(WASM, (&a, &b, &c));
    let accept = env.register(HOOK, (true,));
    let reject = env.register(HOOK, (false,));
    let client = TransferClient::new(&env, &transfer);
    let balances = || {
        env.as_contract(&transfer, || {
            [&a, &b, &c, &new].map(|key| env.storage().persistent().get::<_, u64>(key))
        })
    };
    let count = |hook: &Address| {
        env.as_contract(hook, || {
            env.storage()
                .persistent()
                .get::<_, u32>(&symbol_short!("count"))
        })
    };
    let grant = |to: &Address, amount: u64, hook: &Address| {
        env.mock_auths(&[MockAuth {
            address: &a,
            invoke: &MockAuthInvoke {
                contract: &transfer,
                fn_name: "transfer",
                args: (&a, to, amount, hook).into_val(&env),
                sub_invokes: &[],
            },
        }]);
    };
    let start = [Some(100), Some(20), Some(45), None];
    assert_eq!(balances(), start);
    env.set_auths(&[]);
    assert!(client.try_transfer(&a, &b, &7, &accept).is_err());
    assert_eq!(balances(), start);
    assert_eq!(count(&accept), None);
    grant(&b, 7, &accept);
    assert!(client.try_transfer(&a, &b, &8, &accept).is_err());
    assert_eq!(balances(), start);
    assert_eq!(count(&accept), None);
    grant(&b, 7, &accept);
    client.transfer(&a, &b, &7, &accept);
    let after = [Some(93), Some(27), Some(45), None];
    assert_eq!(balances(), after);
    assert_eq!(count(&accept), Some(1));

    // The rejecting child writes its own counter before failing. Both contracts roll back.
    grant(&b, 11, &reject);
    assert_eq!(
        client.try_transfer(&a, &b, &11, &reject),
        Err(Ok(Error::from_contract_error(19)))
    );
    assert_eq!(balances(), after);
    assert_eq!(count(&reject), None);
    grant(&a, 1, &accept);
    assert!(client.try_transfer(&a, &a, &1, &accept).is_err());
    grant(&b, 94, &accept);
    assert!(client.try_transfer(&a, &b, &94, &accept).is_err());
    assert_eq!(balances(), after);
    assert_eq!(count(&accept), Some(1));

    grant(&new, 93, &accept);
    client.transfer(&a, &new, &93, &accept);
    assert_eq!(balances(), [Some(0), Some(27), Some(45), Some(93)]);
    assert_eq!(count(&accept), Some(2));
}
