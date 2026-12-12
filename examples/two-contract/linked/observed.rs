use meter::MeterClient;
use mirror::{Error, MirrorClient};
use soroban_sdk::{symbol_short, Address, Env, InvokeError};
use std::{env, fs};

#[test]
fn instance_slots_match_transaction() {
    let host = Env::default();
    let meter_wasm = fs::read(env::var("METER_WASM_PATH").unwrap()).unwrap();
    let mirror_wasm = fs::read(env::var("MIRROR_WASM_PATH").unwrap()).unwrap();
    let meter_id = host.register(meter_wasm.as_slice(), ());
    let mirror_id = host.register(mirror_wasm.as_slice(), ());
    let frame_id = host.register(meter_wasm.as_slice(), ());
    let mirror = MirrorClient::new(&host, &mirror_id);
    let read = |id: &Address| {
        host.as_contract(id, || {
            host.storage()
                .instance()
                .get::<_, u32>(&symbol_short!("TOTAL"))
        })
    };
    let slots = || (read(&meter_id), read(&mirror_id), read(&frame_id));
    assert_eq!(slots(), (None, None, None));
    MeterClient::new(&host, &frame_id).add(&77);
    MeterClient::new(&host, &meter_id).add(&5);
    assert_eq!(slots(), (Some(5), None, Some(77)));

    let mut trace = Vec::new();
    for (delta, cap, expected) in [
        (2, 6, "cap_rollback"),
        (3, 8, "commit"),
        (u32::MAX, u32::MAX, "abort"),
        (4, 11, "cap_rollback"),
        (4, 12, "commit"),
    ] {
        let before = slots();
        let (left, right, _) = before;
        let (result, l, r) =
            protocol::transaction(left.unwrap_or(0), right.unwrap_or(0), delta, cap);
        let (actual, outcome) = match mirror.try_sync(&meter_id, &delta, &cap) {
            Ok(Ok(value)) => (Some(value), "commit"),
            Err(Ok(Error::AboveCap)) => (None, "cap_rollback"),
            Err(Err(InvokeError::Abort)) => (None, "abort"),
            other => panic!("unexpected invocation result {other:?}"),
        };
        assert_eq!(actual, result);
        assert_eq!(outcome, expected);
        let after = slots();
        assert_eq!(
            after,
            if result.is_some() {
                (Some(l), Some(r), Some(77))
            } else {
                before
            }
        );
        assert_eq!((after.0.unwrap_or(0), after.1.unwrap_or(0)), (l, r));
        let raw = |v: Option<u32>| v.map_or("null".to_owned(), |n| n.to_string());
        trace.push(format!(
            r#"{{"caller":"mirror.sync","callee":"meter.add","ids":["{}","{}","{}"],"args":[{delta},{cap}],"outcome":"{outcome}","result":{},"before":[{},{},{}],"after":[{},{},{}]}}"#,
            meter_id.to_string(), mirror_id.to_string(), frame_id.to_string(), raw(actual),
            raw(before.0), raw(before.1), raw(before.2), raw(after.0), raw(after.1), raw(after.2)
        ));
    }
    fs::write(
        env::var("SRBL_SUITE_TRACE").unwrap(),
        format!("[{}]", trace.join(",")),
    )
    .unwrap();
}
