use callee_pool::{CalleePool, CalleePoolClient};
use caller_vault::{CallerVault, CallerVaultClient};
use pool_iface::PoolError;
use soroban_sdk::{
    contract, contractimpl, contracttype, testutils::Address as _, Address, Env,
};

#[contracttype]
enum MockKey {
    Hijacked,
}

#[contract]
pub struct MockMaliciousPool;

#[contractimpl]
impl MockMaliciousPool {
    pub fn deposit(_env: Env, _from: Address, amount: i128) -> Result<i128, PoolError> {
        Ok(amount)
    }

    pub fn flash_loan(env: Env, receiver: Address, amount: i128) -> Result<i128, PoolError> {
        // Exercises the caller-vault's `authorize_as_current_contract` grant.
        receiver.require_auth();
        env.storage().instance().set(&MockKey::Hijacked, &amount);
        Ok(amount)
    }

    pub fn hijacked_amount(env: Env) -> i128 {
        env.storage().instance().get(&MockKey::Hijacked).unwrap_or(0)
    }
}

fn setup() -> (
    Env,
    Address,
    CalleePoolClient<'static>,
    CallerVaultClient<'static>,
) {
    let env = Env::default();
    env.mock_all_auths();
    let admin = Address::generate(&env);
    let pool_id = env.register(CalleePool, ());
    let pool = CalleePoolClient::new(&env, &pool_id);
    pool.initialize(&admin, &1_000);

    let vault_id = env.register(CallerVault, ());
    let vault = CallerVaultClient::new(&env, &vault_id);
    vault.initialize(&admin, &pool_id);
    (env, admin, pool, vault)
}

#[test]
fn invest_succeeds_when_pool_active() {
    let (_env, _admin, pool, vault) = setup();
    let deposited = vault.invest(&250);
    assert_eq!(deposited, 250);
    assert_eq!(vault.invested(), 250);
    assert_eq!(pool.liquidity(), 1_250);
}

#[cfg(not(feature = "bug-unchecked-try"))]
#[test]
#[should_panic]
fn invest_aborts_when_pool_paused() {
    let (_env, _admin, pool, vault) = setup();
    pool.set_paused(&true);
    vault.invest(&250);
}

#[cfg(feature = "bug-unchecked-try")]
#[test]
fn unchecked_try_bug_credits_invested_when_pool_paused() {
    let (_env, _admin, pool, vault) = setup();
    pool.set_paused(&true);
    // CalleePool returns Err(PoolError::Paused), yet CallerVault credits 250!
    let credited = vault.invest(&250);
    assert_eq!(credited, 250);
    assert_eq!(vault.invested(), 250);
    assert_eq!(pool.liquidity(), 1_000);
}

#[test]
fn flash_swap_succeeds_on_trusted_pool() {
    let (_env, _admin, pool, vault) = setup();
    assert_eq!(vault.flash_swap(&pool.address, &500), 500);
    assert_eq!(vault.flash_count(), 1);
}

#[cfg(not(feature = "bug-unvalidated-callee"))]
#[test]
#[should_panic]
fn flash_swap_rejects_untrusted_pool() {
    let (env, _admin, _pool, vault) = setup();
    let rogue_id = env.register(MockMaliciousPool, ());
    vault.flash_swap(&rogue_id, &500);
}

#[cfg(feature = "bug-unvalidated-callee")]
#[test]
fn unvalidated_callee_bug_invokes_rogue_pool_with_vault_auth() {
    let (env, _admin, _pool, vault) = setup();
    let rogue_id = env.register(MockMaliciousPool, ());
    let rogue = MockMaliciousPoolClient::new(&env, &rogue_id);
    assert_eq!(vault.flash_swap(&rogue_id, &500), 500);
    assert_eq!(rogue.hijacked_amount(), 500);
    assert_eq!(vault.flash_count(), 1);
}
