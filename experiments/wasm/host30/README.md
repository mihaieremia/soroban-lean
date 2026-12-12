# Compare the pinned fee export with protocol 30 host results

The [fee export proof](../README.md) models one protocol 28 guest. This
additional check runs its exact bytes on the protocol 30 Rust host and
checks the entire returned XDR value in Lean for eight input pairs.
The scope is finite agreement on a synthetic ledger. General runtime
correspondence and deployment identity remain open.

## Offline replay

Use the fee checker's primed Lake dependencies, Lean 4.36.0-rc2,
wasm-tools 1.263.0 and a local Cargo cache for [host.lock](host.lock).
The harness was tested with Rust 1.100.1 on Linux. From the repository root,
choose the artifact to check. The following command reconstructs the original
1,323 bytes from the existing pinned hex file.

```sh
out=$(mktemp -d)
dir=experiments/wasm/host30
python3 -c 'from pathlib import Path; import sys; Path(sys.argv[1]).write_bytes(bytes.fromhex(Path("experiments/wasm/fee.wasm.hex").read_text()))' "$out/fee.wasm"
CARGO_BUILD_JOBS=6 python3 "$dir/recheck.py" "$out/fee.wasm" --out "$out/run"
python3 "$dir/test_recheck.py" -v
```

A successful replay returns `sampled_agreement`. Inspect `run/report.json`,
`run/observations.json`, `run/Observed.lean`, `run/lean.log` and
`run/altered.log`. Use a new output directory for each run. The trusted
[pins](pins.json) bind the original certificate, additional Rust and Lean
sources, dependency lock, and candidate statement fingerprints. The
checker runs automatically with no sign-off step. Compare the artifact,
pins, checker, statement and observation hashes between runs. The binary
and log hashes identify individual builds and can vary with temporary paths.

## What runs

1. The checker verifies the original certificate and the supplied Wasm
   digest `d1504653d8282356354836b515b7f055df198847f268d8d401f455a7a9d8d9f3`.
   It stages source files by digest and builds the [harness](main.rs)
   with Cargo's frozen dependency resolution. It checks the direct host
   dependency, the runtime common crate version 30.0.1 and interface 30.0.
2. Each process hashes the staged binary, links its ledger instance to that
   hash and calls `soroban_env_host::e2e_invoke::invoke_host_function` on
   `split`. The enforcing footprint contains exactly two read-only ledger
   entries, the empty instance and its code. Both have live-until ledger
   10000 at ledger 100. No auth entries, restored keys, module cache,
   diagnostics, test utilities or recording mode are used. The harness
   checks that both entries remain read-only, no new values appear, TTLs
   stay unchanged, and no contract events are returned.
3. The host supplies raw ScVal XDR for zero, ordinary, capped, equal and
   boundary inputs including u32::MAX. The checker verifies the host's
   reported artifact digest, version and arguments against every request.
   It also constructs the expected seven big-endian XDR words directly
   from the two input integers and checks every byte before generating Lean.
   The [Lean bridge](Correspondence.lean) specializes the original
   `fee_export_observation` theorem. For each pair, Lean checks that the
   vector of modeled net and charged guest values, encoded by
   `SorobanLean.Host.ScValEncode`, yields exactly the observed 28 bytes.
   These include the ScVal vector discriminant, presence, length, both u32
   tags and both payloads. The guest vector handle stays internal.
4. The replay changes one payload byte and requires the Lean equality proof
   to fail. The separate tests reject a changed artifact, mismatched host
   version, protocol, input digest or arguments, a truncated result, a
   one-bit change at each of the 28 byte positions and a missing sample.

The bridge relies on the [restricted fee semantics](../certificate.json).
The observations rely on the checker, Rust harness, cached dependencies,
hashes, toolchains and correct capture of the returned bytes. The harness
uses a fresh default budget and synthetic ledger metadata including
encoded entry sizes for rent. CPU and memory figures are observations
under this configuration. No production fee, rent, resource sufficiency,
VM implementation proof, independent approval or deployment claim follows.
