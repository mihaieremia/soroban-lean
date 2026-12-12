#[cfg(test)]
mod tests {
    use soroban_sdk::{testutils::Address as _, Address, Env, Symbol};

    mod governor {
        soroban_sdk::contractimport!(file = "governor.wasm");
    }

    #[test]
    fn initialized_query() {
        let env = Env::default();
        let id = env.register(governor::WASM, ());
        let client = governor::Client::new(&env, &id);
        let settings = governor::GovernorSettings {
            proposal_threshold: 10000000,
            vote_delay: 17280,
            vote_period: 86400,
            timelock: 8640,
            grace_period: 120960,
            quorum: 100,
            counting_type: 2,
            vote_threshold: 5100,
        };
        client.initialize(&Address::generate(&env), &Address::generate(&env), &settings);
        let stored = || env.as_contract(&id, || {
            env.storage().instance().get::<_, governor::GovernorSettings>(&Symbol::new(&env, "Settings"))
        });
        assert_eq!(stored(), Some(settings.clone()));
        for _ in 0..2 {
            assert_eq!(client.settings(), settings);
            assert_eq!(stored(), Some(settings.clone()));
        }
    }
}
