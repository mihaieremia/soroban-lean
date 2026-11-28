#![no_std]

use soroban_sdk::{contract, contracterror, contractimpl, contracttype, Env, U256};

const BPS_SCALE: u32 = 10_000;

#[contracttype]
#[derive(Clone)]
pub struct Market {
    pub assets: u128,
    pub fee_bps: u32,
    pub shares: u128,
}

#[contracttype]
#[derive(Clone)]
pub struct Position {
    pub shares: u128,
}

#[contracttype]
#[derive(Clone)]
pub struct Quote {
    pub fee: u128,
    pub gross: u128,
    pub net: u128,
    pub numerator: U256,
}

#[contracterror]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(u32)]
pub enum QuoteError {
    EmptyMarket = 1,
    ExcessShares = 2,
    InvalidFee = 3,
    Arithmetic = 4,
}

#[contract]
pub struct VaultQuote;

#[contractimpl]
impl VaultQuote {
    pub fn quote(env: Env, market: Market, position: Position) -> Result<Quote, QuoteError> {
        if market.shares == 0 {
            return Err(QuoteError::EmptyMarket);
        }
        if position.shares > market.shares {
            return Err(QuoteError::ExcessShares);
        }
        if market.fee_bps > BPS_SCALE {
            return Err(QuoteError::InvalidFee);
        }

        let numerator =
            U256::from_u128(&env, position.shares).mul(&U256::from_u128(&env, market.assets));
        let gross = numerator.div(&U256::from_u128(&env, market.shares));
        let fee = gross
            .mul(&U256::from_u32(&env, market.fee_bps))
            .add(&U256::from_u32(&env, BPS_SCALE - 1))
            .div(&U256::from_u32(&env, BPS_SCALE));
        let net = gross.sub(&fee);

        Ok(Quote {
            fee: fee.to_u128().ok_or(QuoteError::Arithmetic)?,
            gross: gross.to_u128().ok_or(QuoteError::Arithmetic)?,
            net: net.to_u128().ok_or(QuoteError::Arithmetic)?,
            numerator,
        })
    }
}
