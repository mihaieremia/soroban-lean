#[cfg(test)]
mod tests {
    use soroban_sdk::{testutils::Address as _, Address, Env};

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
            timelock: 17280,
            grace_period: 120960,
            quorum: 100,
            counting_type: 2,
            vote_threshold: 5100,
        };
        client.initialize(&Address::generate(&env), &Address::generate(&env), &settings);
        assert_eq!(client.settings(), settings);
        assert_eq!(client.settings(), settings);
    }
}
