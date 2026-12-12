#[cfg(test)]
mod tests {
    use soroban_sdk::{testutils::Address as _, Address, BytesN, Env, String};
    mod factory {
        soroban_sdk::contractimport!(file = "pool_factory.wasm");
    }
    const POOL: &[u8] = include_bytes!("pool.wasm");

    #[test]
    fn deployed_membership() {
        let env = Env::default();
        env.cost_estimate().budget().reset_unlimited();
        env.mock_all_auths_allowing_non_root_auth();
        let init = factory::PoolInitMeta {
            pool_hash: env.deployer().upload_contract_wasm(POOL),
            backstop: Address::generate(&env),
            blnd_id: Address::generate(&env),
        };
        let id = env.register(factory::WASM, (init,));
        let client = factory::Client::new(&env, &id);
        let admin = Address::generate(&env);
        let oracle = Address::generate(&env);
        let deploy = |name: &str, salt: u8| {
            client.deploy(&admin, &String::from_str(&env, name),
                &BytesN::from_array(&env, &[salt; 32]), &oracle,
                &1_000_000, &6, &10_000_000)
        };
        let first = deploy("pool1", 1);
        let second = deploy("pool2", 2);
        let members = [client.is_pool(&first), client.is_pool(&second),
                       client.is_pool(&Address::generate(&env))];
        println!("distinct={} membership={members:?}", first != second);
        assert_ne!(first, second);
        assert_eq!(members, [true, true, false]);
    }
}
