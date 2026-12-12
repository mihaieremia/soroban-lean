// Independent library trace for the frame-local operations in host 30.0.1.
// This does not exercise host objects, metering or frame dispatch.
use hmac::{Hmac, Mac};
use rand::{
    distributions::{Distribution, Uniform},
    seq::SliceRandom,
    RngCore, SeedableRng,
};
use rand_chacha::ChaCha20Rng;
use sha2::{Digest, Sha256};

fn emit_bytes(rng: &mut ChaCha20Rng, len: usize) {
    let mut bytes = vec![0; len];
    rng.fill_bytes(&mut bytes);
    println!("{} {bytes:?}", rng.get_word_pos());
}

fn main() {
    let salt = Sha256::digest(b"Public Global Stellar Network ; September 2015");
    for tag in [0u8, 1, 7, 42, 127, 128, 254, 255] {
        let mut mac = Hmac::<Sha256>::new_from_slice(&salt).unwrap();
        let seed: [u8; 32] = std::array::from_fn(|i| tag.wrapping_add(i as u8));
        mac.update(&seed);
        let mut rng = ChaCha20Rng::from_seed(mac.finalize().into_bytes().into());
        println!("seed {tag}");
        for len in [0, 1, 2, 3, 4, 5, 63, 64, 65, 257] {
            emit_bytes(&mut rng, len);
        }
        let max = u64::MAX;
        for (lo, hi) in [
            (0, max),
            (max, max),
            (max - 1, max),
            (9, 300),
            (0, 1 << 63),
            (2, 10_000_000_000_000_000_000),
        ] {
            let n = Uniform::from(lo..=hi).sample(&mut rng);
            println!("{} {n}", rng.get_word_pos());
        }
        for len in [0, 1, 2, 12, 33, 65] {
            let mut xs: Vec<_> = (0..len).collect();
            xs.shuffle(&mut rng);
            println!("{} {xs:?}", rng.get_word_pos());
        }
        let mut child_seed = [0; 32];
        rng.fill_bytes(&mut child_seed);
        emit_bytes(&mut ChaCha20Rng::from_seed(child_seed), 33);
        emit_bytes(&mut rng, 33);
    }
}
