#![no_std]
use soroban_sdk::{contract, contractimpl, contracttype, Env, IntoVal, TryFromVal, Val};

#[contracttype]
#[derive(Clone, Debug, PartialEq)]
pub enum Permit {
    Off,
    Granted(u32),
}

// Declaration order deliberately differs from the SDK's symbol ordering.
#[contracttype]
#[derive(Clone, Debug, PartialEq)]
pub struct Position {
    pub live: bool,
    pub amount: i128,
    pub limit: Option<u32>,
}

#[contracttype]
#[derive(Clone, Debug, PartialEq)]
pub struct Envelope {
    pub position: Position,
    pub permit: Permit,
}

#[contract]
pub struct Registry;

#[contractimpl]
impl Registry {
    // Successful projections return the canonical record. Conversion errors return Void.
    pub fn probe(env: Env, kind: u32, value: Val) -> Val {
        if kind == 0 {
            Position::try_from_val(&env, &value).ok().into_val(&env)
        } else {
            Permit::try_from_val(&env, &value).ok().into_val(&env)
        }
    }

    pub fn split(amount: u32, requested: u32) -> Envelope {
        Envelope {
            position: Position {
                live: requested & 1 != 0,
                amount: match amount {
                    0 => i128::MIN,
                    u32::MAX => i128::MAX,
                    n => i128::from(n) - 1,
                },
                limit: if requested & 2 != 0 {
                    Some(amount)
                } else {
                    None
                },
            },
            permit: if requested & 4 != 0 {
                Permit::Granted(amount)
            } else {
                Permit::Off
            },
        }
    }
}
