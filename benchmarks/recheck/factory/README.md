# Blend v2 pool factory observations

Blend Capital's [factory regression](https://github.com/blend-capital/blend-contracts-v2/blob/0bf9b74d22affa230554c0422d29936011c61e75/pool-factory/src/test.rs#L15-L117)
and [membership query](https://github.com/blend-capital/blend-contracts-v2/blob/0bf9b74d22affa230554c0422d29936011c61e75/pool-factory/src/pool_factory.rs#L39-L45)
supply the expected result. Two successful deployments with distinct salts yield
distinct addresses. Both addresses are members and a fresh unrelated address
is not. The trial uses [the fork at 620c5c3](https://github.com/mihaieremia/blend-contracts-v2/tree/620c5c3024937e79131684685953cfb29ceaa657)
whose `pool-factory` subtree matches that upstream revision.

Run from the soroban-lean root with a trusted local clone containing the pinned
commit, a fresh output path and an installed CLI.

```sh
export SRBL_BIN="$(command -v srbl)"
benchmarks/recheck/factory/check.sh ../blend-contracts-v2 /tmp/factory-run
```

The runner uses a disposable Git archive, runs the archived Makefile and
checks SHA-256 pins for the archive, optimized Wasm files and lockfiles. To
skip compilation of the contracts, supply a third argument pointing to an
existing directory containing both pinned `pool_factory.wasm` and `pool.wasm`.
Cargo runs offline and requires primed caches for both toolchains. The trial
used Linux x86-64, Git 2.43.0, GNU coreutils, tar, make, jq, Stellar CLI 30.0.1,
Rust 1.81.0 with `wasm32-unknown-unknown` for builds, Rust 1.86.0 with
`wasm32v1-none` for inventory and srbl 0.2.0rc1. See `versions.log` for the
local CLI and compiler versions. Check the extraction tools separately.

```sh
"$AENEAS_HOME/aeneas" -version            # nightly-2026.11.12-0d21a9e
"$AENEAS_HOME/charon" version             # 0.1.315 (454586e9)
"$AENEAS_HOME/charon" toolchain-version   # nightly-2026-09-17
```

* `native.log` runs the archived test with the native factory and optimized pool.
* `wasm.log` runs an independent SDK 22.0.7 observer with both optimized modules.
  Its salts are repeated bytes 1 and 2. Expect `distinct=true membership=[true, true, false]`.
* `scan/report.json` inventories a separate unoptimized build. The trial
  translated `is_pool` with seven opaque functions after an extraction-only
  compatibility adjustment. Both `deploy` and `__constructor` required adapters.
  The runner checks the endpoint set and prints statuses so improvements remain visible.

Both examples use mock authorization and unlimited test budgets. These are
local observations only. They establish no general membership theorem,
compiler correspondence, live deployment behavior or independent approval.
See [blend.sh](../blend.sh) for separate proof replays.
