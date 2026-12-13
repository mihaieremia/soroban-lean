# Stateful SDK 30 storage updates

Run from the repository root with locally cached dependencies, Stellar CLI,
Rust with the wasm32v1-none target and the project's Lean toolchain.

```sh
lake build SorobanLean.SDK.EffectfulStorage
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
