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

    assert_eq!(totals(), (0, 0));
    assert_eq!(mirror.sync(&meter_id, &7, &12), 7);
    assert_eq!(totals(), (7, 7));
    assert!(matches!(
        mirror.try_sync(&meter_id, &6, &12),
        Err(Ok(Error::AboveCap))
    ));
    assert_eq!(totals(), (7, 7));
    assert_eq!(mirror.sync(&meter_id, &5, &12), 12);
    assert_eq!(totals(), (12, 12));
    assert!(mirror.try_sync(&meter_id, &u32::MAX, &u32::MAX).is_err());
    assert_eq!(totals(), (12, 12));
}
