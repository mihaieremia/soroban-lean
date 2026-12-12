// Feed Lean's points to the pinned host's Arkworks Ate pairing checks.
use soroban_env_host::{
    xdr::{ScErrorCode, ScErrorType},
    Env, EnvBase, Host, LedgerInfo, Val,
};
use std::io::{self, Read};

fn main() {
    assert_eq!(soroban_env_host::VERSION.pkg, "30.0.1");
    let mut input = io::stdin().lock();
    for case in 1..=15 {
        let host = Host::default();
        host.set_ledger_info(LedgerInfo {
            protocol_version: 30,
            ..Default::default()
        })
        .unwrap();
        let mut header = [0; 4];
        input.read_exact(&mut header).unwrap();
        let [width, n, m, expected] = header;
        let mut points = |count, size| {
            let mut buf = vec![0; size];
            let values: Vec<Val> = (0..count)
                .map(|_| {
                    input.read_exact(&mut buf).unwrap();
                    host.bytes_new_from_slice(&buf).unwrap().into()
                })
                .collect();
            host.vec_new_from_slice(&values).unwrap()
        };
        let ps = points(n, 2 * usize::from(width));
        let qs = points(m, 4 * usize::from(width));
        let result = match width {
            32 => host.bn254_multi_pairing_check(ps, qs),
            48 => host.bls12_381_multi_pairing_check(ps, qs),
            _ => panic!("unexpected field size"),
        };
        let actual = match result {
            Ok(b) => u8::from(bool::from(b)),
            Err(e) => {
                assert_eq!(
                    e.error,
                    (ScErrorType::Crypto, ScErrorCode::InvalidInput).into(),
                    "case {case}"
                );
                2
            }
        };
        assert_eq!(actual, expected, "case {case}");
    }
    assert_eq!(input.read(&mut [0]).unwrap(), 0);
    println!("15 BN254 and BLS12-381 pairing cases matched soroban-env-host 30.0.1");
}
