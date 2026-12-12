use soroban_env_host::{BytesObject, Env, EnvBase, Host, LedgerInfo};
use std::io::Write;

// Big-endian BLS12-381 base field modulus.
const P: [u8; 48] = [
    0x1a, 0x01, 0x11, 0xea, 0x39, 0x7f, 0xe6, 0x9a, 0x4b, 0x1b, 0xa7, 0xb6, 0x43, 0x4b, 0xac, 0xd7,
    0x64, 0x77, 0x4b, 0x84, 0xf3, 0x85, 0x12, 0xbf, 0x67, 0x30, 0xd2, 0xa0, 0xf6, 0xb0, 0xf6, 0x24,
    0x1e, 0xab, 0xff, 0xfe, 0xb1, 0x53, 0xff, 0xff, 0xb9, 0xfe, 0xff, 0xff, 0xff, 0xff, 0xaa, 0xab,
];

fn main() {
    assert_eq!(soroban_env_host::VERSION.pkg, "30.0.1");
    let host = Host::default();
    host.set_ledger_info(LedgerInfo {
        protocol_version: 30,
        ..Default::default()
    })
    .unwrap();
    let data = |x: &[u8]| host.bytes_new_from_slice(x).unwrap();
    let show = |out: BytesObject, len| {
        assert_eq!(u32::from(host.bytes_len(out).unwrap()) as usize, len);
        let mut bytes = vec![0; len];
        host.bytes_copy_to_slice(out, 0u32.into(), &mut bytes)
            .unwrap();
        std::io::stdout().write_all(&bytes).unwrap();
    };
    for n in [0u8, 1, 2, 17] {
        let mut input = [0; 48];
        input[47] = n;
        show(host.bls12_381_map_fp_to_g1(data(&input)).unwrap(), 96);
    }
    let mut last = P;
    last[47] -= 1;
    show(host.bls12_381_map_fp_to_g1(data(&last)).unwrap(), 96);
    for (a, b) in [(0u8, 0u8), (1, 0), (0, 1), (3, 7)] {
        let mut input = [0; 96];
        input[47] = b;
        input[95] = a;
        show(host.bls12_381_map_fp2_to_g2(data(&input)).unwrap(), 192);
    }
    show(
        host.bls12_381_map_fp2_to_g2(data(&last.repeat(2))).unwrap(),
        192,
    );
    for (msg, dst) in [
        (b"".as_slice(), b"srbl".as_slice()),
        (b"abc", b"srbl"),
        (b"abc", &[9; 255]),
        (&[0xff; 129], &[0]),
    ] {
        show(host.bls12_381_hash_to_g1(data(msg), data(dst)).unwrap(), 96);
        show(
            host.bls12_381_hash_to_g2(data(msg), data(dst)).unwrap(),
            192,
        );
    }

    let bad = (
        soroban_env_host::xdr::ScErrorType::Crypto,
        soroban_env_host::xdr::ScErrorCode::InvalidInput,
    );
    let mut invalid_c0 = [0; 96];
    let mut invalid_c1 = [0; 96];
    invalid_c0[48..].copy_from_slice(&P);
    invalid_c1[..48].copy_from_slice(&P);
    for failure in [
        host.bls12_381_map_fp_to_g1(data(&P)),
        host.bls12_381_map_fp2_to_g2(data(&invalid_c1)),
        host.bls12_381_map_fp2_to_g2(data(&invalid_c0)),
        host.bls12_381_hash_to_g1(data(b""), data(b"")),
        host.bls12_381_hash_to_g2(data(b"abc"), data(&[9; 256])),
    ] {
        assert_eq!(failure.unwrap_err().error, bad.into());
    }
}
