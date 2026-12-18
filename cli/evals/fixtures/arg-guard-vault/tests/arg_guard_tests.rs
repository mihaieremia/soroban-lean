use arg_guard_vault::{ArgGuardVault, ArgGuardVaultClient};
use soroban_sdk::{testutils::Address as _, Address, Env};

fn setup() -> (Env, Address, Address, Address, ArgGuardVaultClient<'static>) {
    let env = Env::default();
    env.mock_all_auths();
    let admin = Address::generate(&env);
    let token_a = Address::generate(&env);
    let token_b = Address::generate(&env);
    let contract_id = env.register(ArgGuardVault, ());
    let client = ArgGuardVaultClient::new(&env, &contract_id);
    client.initialize(&admin, &token_a, &token_b);
    (env, admin, token_a, token_b, client)
}

#[cfg(not(feature = "bug-unbounded-fee"))]
#[test]
fn set_fee_accepts_bounded_fee() {
    let (_env, _admin, _a, _b, client) = setup();
    client.set_fee(&500);
    client.set_fee(&1_000);
}

#[cfg(not(feature = "bug-unbounded-fee"))]
#[test]
#[should_panic]
fn set_fee_rejects_excessive_bps() {
    let (_env, _admin, _a, _b, client) = setup();
    client.set_fee(&1_001);
}

#[cfg(feature = "bug-unbounded-fee")]
#[test]
fn unbounded_fee_bug_accepts_over_100_percent() {
    let (_env, _admin, token_a, token_b, client) = setup();
    client.set_fee(&20_000); // 200% fee!
    let out = client.swap_exact(&_admin, &token_a, &token_b, &1_000);
    assert_eq!(out, -1_000);
}

#[cfg(not(feature = "bug-zero-neg-amount"))]
#[test]
fn withdraw_accepts_positive_amount() {
    let (_env, admin, _a, _b, client) = setup();
    assert_eq!(client.withdraw(&admin, &40), 60);
}

#[cfg(not(feature = "bug-zero-neg-amount"))]
#[test]
#[should_panic]
fn withdraw_rejects_zero_amount() {
    let (_env, admin, _a, _b, client) = setup();
    client.withdraw(&admin, &0);
}

#[cfg(not(feature = "bug-zero-neg-amount"))]
#[test]
#[should_panic]
fn withdraw_rejects_negative_amount() {
    let (_env, admin, _a, _b, client) = setup();
    client.withdraw(&admin, &-50);
}

#[cfg(feature = "bug-zero-neg-amount")]
#[test]
fn negative_withdraw_bug_inflates_balance() {
    let (_env, admin, _a, _b, client) = setup();
    // Initial balance is 100; withdrawing -50 inflates balance to 150!
    let new_bal = client.withdraw(&admin, &-50);
    assert_eq!(new_bal, 150);
}

#[cfg(not(feature = "bug-aliased-addr"))]
#[test]
fn swap_exact_works_on_distinct_registered_tokens() {
    let (_env, admin, token_a, token_b, client) = setup();
    client.set_fee(&100);
    assert_eq!(client.swap_exact(&admin, &token_a, &token_b, &1_000), 990);
}

#[cfg(not(feature = "bug-aliased-addr"))]
#[test]
#[should_panic]
fn swap_exact_rejects_aliased_tokens() {
    let (_env, admin, token_a, _token_b, client) = setup();
    client.swap_exact(&admin, &token_a, &token_a, &1_000);
}

#[cfg(not(feature = "bug-aliased-addr"))]
#[test]
#[should_panic]
fn swap_exact_rejects_unregistered_token() {
    let (env, admin, token_a, _token_b, client) = setup();
    let rogue = Address::generate(&env);
    client.swap_exact(&admin, &token_a, &rogue, &1_000);
}

#[cfg(feature = "bug-aliased-addr")]
#[test]
fn aliased_swap_bug_corrupts_pool_balance() {
    let (_env, admin, token_a, _token_b, client) = setup();
    client.set_fee(&100);
    let out = client.swap_exact(&admin, &token_a, &token_a, &1_000);
    assert_eq!(out, 990);
    // Pool balance of token_a started at 10_000; self-swap overwrote it to 10_000 - 990 = 9_010.
    assert_eq!(client.withdraw(&token_a, &9_010), 0);
}
