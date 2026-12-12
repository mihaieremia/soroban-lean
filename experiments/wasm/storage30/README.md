# Replay the storage contract on the protocol 30 host

Run the [storage example](../../../examples/storage-contract/README.md)
from an installed wheel, then compare its exact Wasm with a chain of
enforcing calls on `soroban-env-host 30.0.1`. A Lean theorem relates four
observed writes and reads to the extracted contract and modeled storage.

## Reproduce offline

Use the [primed checkout and matching wheel](../../../docs/tutorials/quickstart.md)
and the local Cargo dependencies from [host.lock](../host30/host.lock).
The example build uses SDK 28 and the wheel's storage dependency lock.
The pinned run used Rust 1.100.1, Stellar CLI 30.0.1 and Lean 4.36.0-rc2
on Linux. From the repository root run

```bash
export SRBL_BIN="$(command -v srbl)"
export CARGO_BUILD_JOBS=3 CARGO_PROFILE_TEST_DEBUG=0 LEAN_NUM_THREADS=3
work=$(mktemp -d)
python3 experiments/wasm/storage30/test_recheck.py
python3 experiments/wasm/storage30/recheck.py --out "$work/run"
cat "$work/run/report.json"
```

Choose a fresh output directory outside any Cargo workspace. The runner
performs its own `srbl demo storage` to build the Wasm, re-extract the
audit implementation, compare generated definitions and check the existing
theorem lock. It requires the demo report, [pins](pins.json) and actual
Wasm digest to match. A build producing different bytes is out of scope.
The artifact used here has SHA-256
`56b6d4a544e3313fe8e4642eb2f4f3a7764d7931d255485d1aca00dffde26fde`.

## What the evidence covers

The [harness](main.rs) supplies a synthetic ledger at sequence 100, a
fixed contract ID and a fresh budget on each call. Every invocation uses
the enforcing footprint. The code and instance stay read-only with live
until ledger 10000. No intervening ledger close, expiry or upgrade occurs.

| Calls | Observation |
| --- | --- |
| 1 | The public getter returns void with no persistent `LIMIT` entry. |
| 2–9 | The setter writes 10, 20, zero and the maximum u32. Each write returns void and yields the expected contract, persistent key and value. The next call receives the exact ledger bytes and TTL returned by the host. Each getter returns the committed value. The new entry lives through ledger 4195 and overwrites preserve this lifetime. |
| 10 | Without authorization, the announcement fails with the expected auth error and returns no ledger changes or contract events. |
| 11 | A matching source-account authorization succeeds and emits one event with the contract ID, topic `LIMIT` and value 42. The checker compares its entire XDR. |
| 12 | The getter still returns the maximum u32. The announcement footprint excluded the persistent slot. |

The checker compares the first five calls with the separately recorded SDK
28 Wasm regression. The [Lean bridge](Correspondence.lean) proves that a
list of well-encoded observations agrees with a sequence of public writes,
atomic core commits, raw cell contents and public reads from any modeled
state whose entire footprint is writable. That sufficient model assumption
is broader than the limited host footprint. The generated `Observed.lean`
instantiates this result with the eight calls in rows 2–9. The runner checks
the theorem types, runs the standard axiom audit and requires Lean to reject
a one-byte change in the first readback.

Inspect `observations.json`, `host.log`, `Observed.lean`, `checked.log`,
`altered.log` and `demo/verification/report.json`. Compare the artifact,
input pins, observation digest and theorem types across runs. Local binary
digests can vary with temporary paths.

A successful result is `sampled_agreement`. The finite host trace assumes
trusted tooling, caches, observer and ledger setup. The Lean theorem
concerns the extracted adapter with modeled storage. The TTL, initial
read and announcement comparisons are runtime checks. General Wasm
semantics, real signatures, resource bounds, network deployment and full
host equivalence remain open.
