use hmac::{Hmac, Mac};
use rand::{
    distributions::{Distribution, Uniform},
    seq::SliceRandom,
};
use rand_chacha::ChaCha20Rng;
use rand_core::{RngCore, SeedableRng};
use sha2::Sha256;

const SALT: [u8; 32] = [
    0x7a, 0xc3, 0x39, 0x97, 0x54, 0x4e, 0x31, 0x75, 0xd2, 0x66, 0xbd, 0x02, 0x24, 0x39, 0xb2, 0x2c,
    0xdb, 0x16, 0x50, 0x8c, 0x01, 0x16, 0x3f, 0x26, 0xe5, 0xcb, 0x2a, 0x3e, 0x10, 0x45, 0xa9, 0x79,
];

fn emit<T: std::fmt::LowerHex>(label: &str, values: &[T]) {
    let hex: Vec<_> = values.iter().map(|v| format!("0x{v:x}")).collect();
    println!("{label} [{}]", hex.join(", "));
}

fn fill(rng: &mut ChaCha20Rng, size: usize, label: &str) {
    let mut output = vec![0; size];
    rng.fill_bytes(&mut output);
    emit(label, &output);
    println!("{label}_word_pos {}", rng.get_word_pos());
}

fn derive(rng: &mut ChaCha20Rng) -> [u8; 32] {
    let mut seed = [0; 32];
    rng.fill_bytes(&mut seed);
    seed
}

fn main() {
    let mut zero = ChaCha20Rng::from_seed([0; 32]);
    let words: Vec<_> = (0..16).map(|_| zero.next_u32()).collect();
    emit("zero_block", &words);

    let seed = std::array::from_fn(|i| i as u8);
    let mut mixed = ChaCha20Rng::from_seed(seed);
    mixed.set_stream(0x0123_4567_89ab_cdef);
    mixed.fill_bytes(&mut [0; 62 * 4]);
    fill(&mut mixed, 1, "partial");
    emit("cross_refill_u64", &[mixed.next_u64()]);
    println!("cross_refill_word_pos {}", mixed.get_word_pos());
    fill(&mut mixed, 9, "after_refill");
    fill(&mut mixed, 0, "empty");

    mixed.set_word_pos((1 << 68) - 1);
    fill(&mut mixed, 5, "wrap_counter");
    mixed.set_word_pos(((1 << 32) + 7) * 16 + 5);
    fill(&mut mixed, 4, "upper_counter");

    let mut hmac = Hmac::<Sha256>::new_from_slice(&SALT).unwrap();
    hmac.update(&seed);
    let unbiased: [u8; 32] = hmac.finalize().into_bytes().into();
    emit("unbiased_seed", &unbiased);
    let mut base = ChaCha20Rng::from_seed(unbiased);
    emit("auth_key", &derive(&mut base));
    emit("test_key", &derive(&mut base));
    let mut frame = ChaCha20Rng::from_seed(derive(&mut base));
    emit("frame_key", &frame.get_seed());
    fill(&mut frame, 13, "frame_bytes");
    println!("base_word_pos {}", base.get_word_pos());

    let mut sampling = ChaCha20Rng::from_seed([0; 32]);
    for (label, low, high) in [
        ("single", 12, 12),
        ("full", 0, u64::MAX),
        ("wide_range", 11, (1 << 63) + 12),
        ("small_range", 17, 40),
    ] {
        emit(label, &[Uniform::from(low..=high).sample(&mut sampling)]);
        println!("{label}_word_pos {}", sampling.get_word_pos());
    }
    let mut values: Vec<u32> = (0..10).collect();
    values.shuffle(&mut sampling);
    emit("shuffle", &values);
    println!("shuffle_word_pos {}", sampling.get_word_pos());
}
