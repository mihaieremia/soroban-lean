use meter::MeterClient;
use mirror::{Error, MirrorClient};
use soroban_sdk::Env;
use std::{env, fs};

#[test]
fn sync_commits_or_rolls_back_both_totals() {
    let host = Env::default();
    let meter_wasm = fs::read(env::var("METER_WASM_PATH").unwrap()).unwrap();
    let mirror_wasm = fs::read(env::var("MIRROR_WASM_PATH").unwrap()).unwrap();
    let meter_id = host.register(meter_wasm.as_slice(), ());
    let mirror_id = host.register(mirror_wasm.as_slice(), ());
    let meter = MeterClient::new(&host, &meter_id);
    let mirror = MirrorClient::new(&host, &mirror_id);
    let totals = || (meter.total(), mirror.total());

    let observe = |delta: u32, cap: u32, outcome: &str| {
        let (left, right) = totals();
        format!(
            r#"{{"caller":"mirror.sync","callee":"meter.add","args":[{delta},{cap}],"outcome":"{outcome}","totals":[{left},{right}]}}"#
        )
    };
    let mut trace = Vec::new();
    assert_eq!(totals(), (0, 0));
    assert_eq!(mirror.sync(&meter_id, &7, &12), 7);
    assert_eq!(totals(), (7, 7));
    trace.push(observe(7, 12, "commit"));
    assert!(matches!(
        mirror.try_sync(&meter_id, &6, &12),
        Err(Ok(Error::AboveCap))
    ));
    assert_eq!(totals(), (7, 7));
    trace.push(observe(6, 12, "cap_rollback"));
    assert_eq!(mirror.sync(&meter_id, &5, &12), 12);
    assert_eq!(totals(), (12, 12));
    trace.push(observe(5, 12, "commit"));
    assert!(mirror.try_sync(&meter_id, &u32::MAX, &u32::MAX).is_err());
    assert_eq!(totals(), (12, 12));
    trace.push(observe(u32::MAX, u32::MAX, "failed_call_rollback"));
    if let Some(path) = env::var_os("SRBL_SUITE_TRACE") {
        fs::write(path, format!("[{}]", trace.join(","))).unwrap();
    }
}
