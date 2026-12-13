// Independent observations of the six platform projects on compiled Wasm.
// This file stays outside all prepared benchmark inputs.
use soroban_sdk::{
    testutils::{storage::Temporary, Address as _, Ledger},
    vec, Address, Bytes, Env, Map,
};

#[test]
fn archive() {
    let env = Env::default();
    let id = trial_archive::Client::new(&env, &env.register(trial_archive::WASM, ()));
    let pages = vec![&env, 2u32, 7];
    assert_eq!(id.count(&pages), 2);
    assert!(id.label(&Bytes::new(&env)));
    assert_eq!(id.lookup(&pages, &1), Some(7));
    assert_eq!(id.lookup(&pages, &2), None);
    assert_ne!(id.bookmark(&pages), Some(7));
    let mut keys = Map::new(&env);
    keys.set(5, 6);
    keys.set(5, 7);
    assert_eq!(id.subjects(&keys), 1);
}

#[test]
fn silo() {
    let env = Env::default();
    let id = trial_silo::Client::new(&env, &env.register(trial_silo::WASM, ()));
    assert_ne!(id.sample(), 1);
    id.seed(&4);
    assert_eq!(id.sample(), 4);
    id.increase(&5);
    assert_eq!(id.sample(), 9);
    id.move_out(&3);
    assert_eq!((id.sample(), id.shipped()), (6, 3));
    assert!(id.try_move_out(&7).is_err());
    assert_eq!((id.sample(), id.shipped()), (6, 3));
}

#[test]
fn lease() {
    let env = Env::default();
    let address = env.register(trial_lease::WASM, ());
    let id = trial_lease::Client::new(&env, &address);
    let ttl = || env.as_contract(&address, || env.storage().temporary().get_ttl(&3u32));
    let read = || env.as_contract(&address, || env.storage().temporary().get::<_, u32>(&3u32));
    id.save(&7);
    assert_eq!(read(), Some(7));
    assert!(ttl() < 1000);
    id.renew();
    assert_eq!(ttl(), 5000);
    id.keep(&19);
    assert_ne!(read(), Some(19));
    id.clear();
    assert!(!id.seen());
    id.save(&9);
    let after_expiry = env.ledger().sequence() + ttl() + 1;
    env.ledger().set_sequence_number(after_expiry);
    assert!(!id.seen());
}

#[test]
fn badges() {
    let env = Env::default();
    let id = trial_badges::Client::new(&env, &env.register(trial_badges::WASM, ()));
    let a = Address::generate(&env);
    let b = Address::generate(&env);
    let c = Address::generate(&env);
    assert!(!id.occupied(&a));
    assert_eq!(id.lookup(&a), 0);
    assert!(id.try_assign(&a, &3).is_err());
    assert!(!id.occupied(&a));
    id.mock_all_auths().assign(&a, &2);
    id.mock_all_auths().assign(&b, &4);
    id.mock_all_auths().assign(&c, &9);
    id.mock_all_auths().exchange(&a, &b);
    assert_eq!((id.lookup(&a), id.lookup(&b), id.lookup(&c)), (4, 2, 9));
    assert!(id.try_revoke(&a).is_err());
    assert_eq!(id.lookup(&a), 4);
    id.mock_all_auths().revoke(&a);
    assert!(!id.occupied(&a));
}

#[test]
fn echo() {
    let env = Env::default();
    let peer = env.register(trial_echo::WASM, ());
    let sender = trial_echo::Client::new(&env, &env.register(trial_echo::WASM, ()));
    let remote = trial_echo::Client::new(&env, &peer);
    assert_eq!(sender.accept(&2), 2);
    assert_eq!(sender.value(), 2);
    assert_eq!(sender.relay(&peer, &4), 4);
    assert_eq!(remote.value(), 4);
    assert!(sender.try_revert(&peer, &6).is_err());
    assert_eq!((sender.value(), remote.value()), (2, 4));
    assert_eq!(sender.forward(&peer, &8), 8);
    assert_ne!(remote.value(), 4);
}

#[test]
fn harbor() {
    let env = Env::default();
    let arrival = trial_inbound::Client::new(&env, &env.register(trial_inbound::WASM, ()));
    assert_eq!(arrival.moor(&4, &3), 3);
    assert_eq!(arrival.offload(&5, &7), 35);
    assert_eq!(arrival.inbound(&6, &8), 14);
    let departure = trial_outbound::Client::new(&env, &env.register(trial_outbound::WASM, ()));
    assert_eq!(departure.headroom(&4, &5), 5);
    assert_ne!(departure.outbound(&5, &3), 3);
}
