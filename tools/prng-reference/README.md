# Protocol 30 PRNG reference vectors

This standalone Rust program records the byte stream, cursor, seeding, range
sampling, and shuffle behavior used by the Soroban host at
`6e6c4a87f46c7fdab0c2e2be82901b1e32378223`. Its manifest pins the direct
PRNG and HMAC dependencies from the host's Cargo lockfile.

Run the reference from the repository root.

```sh
cargo run --locked --quiet --manifest-path tools/prng-reference/Cargo.toml |
  diff - tools/prng-reference/vectors.txt
```

Build the Lean checks from the repository root.

```sh
lake build SorobanLean.Host.ChaCha20Vectors \
  SorobanLean.Host.Protocol30PrngVectors SorobanLean.Host.PrngSamplingVectors
```

The Rust reference calls the pinned dependencies directly. The HMAC salt and
the two child draws before the first frame are taken from the pinned host
source. The reference exercises the deterministic stream and its cursor.
It does not invoke guest imports or test budget charges.
