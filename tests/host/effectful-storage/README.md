# Stateful SDK 30 storage updates

Run from the repository root with locally cached dependencies, Stellar CLI,
Rust with the wasm32v1-none target and the project's Lean toolchain.

```sh
lake build SorobanLean.SDK.UpdateHistory
lake env lean tests/host/EffectfulStorage.lean
tests/host/effectful-storage/check.sh \
  .srbl/sdk-matrix/host_all/Cargo.lock \
  .srbl/sdk-matrix/guest/Cargo.lock \
  .srbl/sdk-effects-fresh
```

The first lock comes from the native testutils SDK inventory. The second
comes from the default Wasm SDK inventory. Supply a fresh output directory.
Use `scripts/compat/sdk_inventory.py` to generate the inputs if absent.

The Rust tests invoke the same synthetic contract natively and as compiled
Wasm under SDK testutils. Both check the six return values and read the four
stored values in a subsequent host frame. The Lean tests prove those expected
values for a decoded ledger and separately check TTL, rollback and denied
access. The fixture catches a final write based on pre-callback state, a
callback error that spuriously reverts side effects, and storage classes
sharing the wrong key space.

The two executions provide concrete differential evidence. They do not prove
Rust extraction, compilation, physical storage representation, host metering
or equivalence for all SDK feature sets.

The history test starts with fresh storage and makes four separate invocations.
It stores 8, then a callback stores 43 and returns an ordinary error carrying
8. The caller handles that error and returns its payload. The third callback
stores 99 and raises contract error 17. The subsequent read must still see 43.
The fourth invocation increments the retained value and returns 44. Both Rust
runs check storage after each invocation. The Lean example records the inner
error before the caller handles it, the exact host error and final entry TTL.

`UpdateHistory.induction` covers arbitrary lists of typed requests in the
decoded model. The step obligation distinguishes the two kinds of failure
and successful writeback. `failed_history` proves that an all-host-error
sequence leaves storage unchanged. It makes no claim that diagnostic events
or authentication trackers are identical after rollback.
