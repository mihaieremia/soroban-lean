use soroban_sdk::{testutils::Address as _, Address, Env};

mod imported {
    soroban_sdk::contractimport!(file = "capped.wasm");
}

#[test]
fn initialized_supply() {
    let env = Env::default();
    let user = Address::generate(&env);
    for (cap, amounts) in [(1000_i128, [600, 400]), (i128::MAX, [i128::MAX - 1, 1])] {
        let id = env.register(imported::WASM, (cap,));
        let client = imported::Client::new(&env, &id);
        assert_eq!(client.cap(), cap);
        assert_eq!(client.total_supply(), 0);
        let mut expected = 0;
        for amount in amounts {
            client.mint(&user, &amount);
            expected += amount;
            assert_eq!(client.total_supply(), expected);
            assert_eq!(client.balance(&user), expected);
            assert_eq!(client.cap(), cap);
            println!("mint={amount} supply={expected} cap={cap}");
        }
        assert!(client.try_mint(&user, &1).is_err());
        assert_eq!(client.total_supply(), cap);
        println!("extra mint rejected, supply={cap}");
    }
}
