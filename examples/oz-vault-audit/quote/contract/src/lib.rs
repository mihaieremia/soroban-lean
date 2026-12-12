#![no_std]

use soroban_sdk::{contract, contractimpl, Env};

#[contract]
pub struct VaultQuote;

#[contractimpl]
impl VaultQuote {
    /// Local offset-zero deposit preview. Round down with one virtual share and asset.
    pub fn quote(_env: Env, assets: u32, total_assets: u32, total_supply: u32) -> u64 {
        (assets as u64) * (total_supply as u64 + 1) / (total_assets as u64 + 1)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn preview_rounds_down() {
        let env = Env::default();
        assert_eq!(VaultQuote::quote(env.clone(), 5, 6, 2), 2);
        assert_eq!(VaultQuote::quote(env, 1, 1, 0), 0);
    }
}
