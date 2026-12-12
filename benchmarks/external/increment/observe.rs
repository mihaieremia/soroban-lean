#[cfg(test)]
mod tests {
    use soroban_sdk::{symbol_short, testutils::storage::Instance, Env};

    mod imported {
        soroban_sdk::contractimport!(file = "increment.wasm");
    }

    #[test]
    fn return_and_instance_value_agree() {
        let env = Env::default();
        let id = env.register(imported::WASM, ());
        let client = imported::Client::new(&env, &id);
        let observe = || env.as_contract(&id, || {
            let instance = env.storage().instance();
            (instance.get::<_, u32>(&symbol_short!("COUNTER")), instance.get_ttl())
        });
        let (initial, ttl) = observe();
        assert_eq!(initial, None);
        println!("initial=absent ttl={ttl}");
        for before in [None, Some(1u32), Some(41), Some(u32::MAX - 1)] {
            if let Some(value) = before {
                env.as_contract(&id, || {
                    env.storage().instance().set(&symbol_short!("COUNTER"), &value);
                });
            }
            assert_eq!(observe().0, before);
            let result = client.increment();
            let (after, live) = observe();
            assert_eq!(result, before.unwrap_or(0) + 1);
            assert_eq!(after, Some(result));
            println!("before={before:?} result={result} committed={after:?} ttl={live}");
        }
    }
}
