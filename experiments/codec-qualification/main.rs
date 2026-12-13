// Exercise SDK-generated IntoVal and TryFromVal on the same Rust types as the guest.
use inventory::{Envelope, Permit, Position, Registry};
use soroban_sdk::{xdr::ToXdr, Env, IntoVal, Map, Symbol, TryFromVal, Val, Vec};

fn wire(env: &Env, val: Val) -> String {
    val.to_xdr(env).iter().map(|b| format!("{b:02x}")).collect()
}

fn main() {
    let env = Env::default();
    let sym = |s| Symbol::new(&env, s);
    if std::env::args().nth(1).as_deref() == Some("unknown-tag") {
        let mut variant = Vec::<Val>::new(&env);
        variant.push_back(sym("Other").into_val(&env));
        println!("unknown_tag {}", wire(&env, variant.to_val()));
        let _ = Permit::try_from_val(&env, &variant.to_val());
        return;
    }
    for amount in [0, 1, 42, u32::MAX] {
        for requested in 0..8 {
            let item = Registry::split(amount, requested);
            let val: Val = item.clone().into_val(&env);
            assert_eq!(Envelope::try_from_val(&env, &val).unwrap(), item);
            println!("envelope {amount} {requested} {}", wire(&env, val));
        }
    }
    let item = Registry::split(42, 7);
    let position: Val = item.position.into_val(&env);
    let mut fields = Map::<Symbol, Val>::try_from_val(&env, &position).unwrap();
    fields.remove(sym("limit"));
    fields.set(sym("extra"), false.into_val(&env));
    let raw = fields.to_val();
    let projected = Position::try_from_val(&env, &raw).unwrap();
    assert_eq!(
        projected,
        Position {
            limit: None,
            ..item.position
        }
    );
    println!(
        "project {} {}",
        wire(&env, raw),
        wire(&env, projected.into_val(&env))
    );
    fields.set(sym("limit"), false.into_val(&env));
    assert!(Position::try_from_val(&env, &fields.to_val()).is_err());
    println!("wrong_type {}", wire(&env, fields.to_val()));
    fields.remove(sym("limit"));
    fields.remove(sym("live"));
    assert!(Position::try_from_val(&env, &fields.to_val()).is_err());
    println!("absent {}", wire(&env, fields.to_val()));
    let mut variant = Vec::<Val>::new(&env);
    variant.push_back(sym("Granted").into_val(&env));
    variant.push_back(false.into_val(&env));
    assert!(Permit::try_from_val(&env, &variant.to_val()).is_err());
    println!("wrong_payload {}", wire(&env, variant.to_val()));
}
