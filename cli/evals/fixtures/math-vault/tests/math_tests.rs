use math_vault::{MathVault, MathVaultClient};
use soroban_sdk::{
    testutils::Address as _,
    token::{Client as TokenClient, StellarAssetClient},
    Address, Env,
};

fn setup() -> (Env, Address, Address, Address, MathVaultClient<'static>) {
    let env = Env::default();
    env.mock_all_auths();
    let admin = Address::generate(&env);
    let issuer = Address::generate(&env);
    let sac = env.register_stellar_asset_contract_v2(issuer);
    let token_addr = sac.address();
    let vault_id = env.register(MathVault, (&admin, &token_addr));
    let client = MathVaultClient::new(&env, &vault_id);
    (env, admin, token_addr, vault_id, client)
}

#[test]
fn deposit_and_convert_to_shares_work() {
    let (env, _admin, token_addr, _vault_id, client) = setup();
    let user = Address::generate(&env);
    StellarAssetClient::new(&env, &token_addr).mint(&user, &1_000);
    let minted = client.deposit(&user, &400);
    assert_eq!(minted, 400);
    assert_eq!(client.convert_to_shares(&250), 250);
    assert_eq!(TokenClient::new(&env, &token_addr).balance(&user), 600);
}

#[cfg(not(feature = "bug-trunc-cast"))]
#[test]
fn set_rate_u64_accepts_u32_range() {
    let (_env, _admin, _token_addr, _vault_id, client) = setup();
    assert_eq!(client.set_rate_u64(&42), 42);
    assert_eq!(client.set_rate_u64(&(u32::MAX as i128)), u32::MAX);
}

#[cfg(not(feature = "bug-trunc-cast"))]
#[test]
#[should_panic]
fn set_rate_u64_rejects_truncation_overflow() {
    let (_env, _admin, _token_addr, _vault_id, client) = setup();
    // 2^32 + 1 must panic rather than silently truncating to 1.
    client.set_rate_u64(&((u32::MAX as i128) + 2));
}

#[cfg(feature = "bug-trunc-cast")]
#[test]
fn set_rate_u64_truncation_bug_wraps_silently() {
    let (_env, _admin, _token_addr, _vault_id, client) = setup();
    let wrapped = client.set_rate_u64(&((u32::MAX as i128) + 2));
    assert_eq!(wrapped, 1);
}

#[cfg(not(feature = "bug-div-before-mul"))]
#[test]
fn mul_before_div_preserves_precision_and_avoids_i128_overflow() {
    let (_env, _admin, _token_addr, _vault_id, client) = setup();
    assert_eq!(client.mul_before_div(&999, &2_000, &1_000), 1_998);
    let large = 10_000_000_000_000_000_000_000_i128; // 10^22; large*large overflows i128
    assert_eq!(client.mul_before_div(&large, &large, &large), large);
}

#[cfg(feature = "bug-div-before-mul")]
#[test]
fn div_before_mul_bug_loses_all_value() {
    let (_env, _admin, _token_addr, _vault_id, client) = setup();
    // (999 / 1000) * 2000 == 0 instead of 1998.
    assert_eq!(client.mul_before_div(&999, &2_000, &1_000), 0);
}
