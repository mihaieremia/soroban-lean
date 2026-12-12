# One-step lending trial

This trial checks the existing [pool settlement proof](https://github.com/XOXNO/rs-lending-xlm/blob/2ac534afd2d852579aaf209ed58c79ec1683f6c6/verification/aeneas/lean/PoolAeneas/Proofs/Legs2.lean#L12) and a [single repayment regression](https://github.com/XOXNO/rs-lending-xlm/blob/2ac534afd2d852579aaf209ed58c79ec1683f6c6/tests/test-harness/tests/strategy/happy.rs#L480) at public revision `2ac534afd2d852579aaf209ed58c79ec1683f6c6`. The [two-settlement pilot](../../../cli/pilots/net-settlement.json) stays open. This revision lacks both `SorobanBridge/NetSettlement.lean` and the `wasm_net_settlement` regression target.

Use a trusted local mirror containing the public revision, the installed srbl wheel and a soroban-lean checkout containing Git object `e3462ef98f201340d37387fa735f8feb04c49071`. Prime the fee example's Lake packages and the lending Cargo dependencies, including the extraction crates and test harness. The run used Rust 1.99.1 with wasm32v1-none, Stellar CLI 30.0.1, the consumer's pinned Lean toolchain and the [pinned extraction bundle](../../../cli/compatibility.json) under `AENEAS_HOME`.

From the soroban-lean checkout, choose a new output directory.

```sh
SRBL_BIN="$(command -v srbl)" CARGO_BUILD_JOBS=6 LEAN_NUM_THREADS=6 \
  python3 benchmarks/recheck/lending/run.py ../rs-lending-xlm --out .srbl/lending-one-step
```

The runner fetches the two exact commits from local Git objects into disposable directories. It reuses the extraction driver, contract definitions and six generated-file checks from the pilot. It writes a separate one-step manifest and copies the [one-step statement fingerprint](one-step.lock.json) into the output directory. The original manifest and locks remain unchanged.

Read `suite/report.json`, `suite/composition.json` and `suite/test-one_step.log`. Under the pool invariant, synchronization, decimal and representability hypotheses, a positive successful settlement reduces both scaled positions. Market totals decrease by the corresponding position deltas. The regression uses a native controller with freshly built pool and position NFT Wasm. It checks the changes to debt and collateral in one same-asset repayment. The suite also builds the controller Wasm and inventories its exports separately.

Extraction, stand-ins and host behavior remain assumptions. Two successive calls, general compiled execution, deployment identity and independent owner approval remain outside this result.
