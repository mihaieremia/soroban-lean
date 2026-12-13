// Companion to tests/host/StructCodec.lean. Deliberately use non-alphabetical declaration order.
use soroban_sdk::{contracttype, Env, IntoVal, Map, Symbol, TryFromVal, Val};

#[contracttype]
#[derive(Debug, PartialEq)]
pub struct Record {
    pub live: bool,
    pub amount: u32,
    pub limit: Option<u32>,
}

#[contracttype]
#[derive(Debug, PartialEq)]
pub struct Nested {
    pub inner: Record,
}

fn main() {
    let env = Env::default();
    let key = |k| Symbol::new(&env, k);
    for amount in [0, 42, u32::MAX] {
        for limit in [None, Some(0), Some(42), Some(u32::MAX)] {
            for live in [false, true] {
                let record = Record {
                    live,
                    amount,
                    limit,
                };
                let raw: Val = record.into_val(&env);
                let mut m = Map::<Symbol, Val>::try_from_val(&env, &raw).unwrap();
                assert_eq!(m.len(), 3);
                let value = m.get(key("limit")).unwrap();
                match limit {
                    None => assert!(value.is_void()),
                    Some(n) => assert_eq!(u32::try_from(value).unwrap(), n),
                }
                assert_eq!(Record::try_from_val(&env, &raw).unwrap(), record);
                m.set(key("extra"), false.into_val(&env));
                m.remove(key("limit"));
                let projected = Record::try_from_val(&env, &m.to_val()).unwrap();
                assert_eq!(
                    projected,
                    Record {
                        live,
                        amount,
                        limit: None
                    }
                );
                m.set(key("limit"), false.into_val(&env));
                assert!(Record::try_from_val(&env, &m.to_val()).is_err());
                m.remove(key("limit"));
                m.remove(key("live"));
                assert!(Record::try_from_val(&env, &m.to_val()).is_err());
                let nested = Nested { inner: record };
                let val: Val = nested.into_val(&env);
                assert_eq!(Nested::try_from_val(&env, &val).unwrap(), nested);
            }
        }
    }
    println!("24 decoded record cases passed");
}
