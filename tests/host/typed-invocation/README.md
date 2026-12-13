# Typed calls on SDK 30.0.0

From the repository root with cached SDK inventory locks, run

```sh
lake build SorobanLean.SDK.TypedInvocation
lake env lean tests/host/TypedInvocation.lean
tests/host/typed-invocation/check.sh \
  .srbl/sdk-matrix/host_all/Cargo.lock \
  .srbl/sdk-matrix/guest/Cargo.lock \
  .srbl/sdk-typed-fresh
```

The script reuses the [storage fixture harness](../effectful-storage/README.md)
with this synthetic caller and callee. It executes native and compiled Wasm
contracts under SDK testutils. Each run checks seven return outcomes and
reads the callee's persistent slot after each call.

The Lean cases cover typed success, known and unknown contract errors,
conversion mismatch in strict and recoverable calls, reentry and a separate
nonrecoverable host trap. The strict panic code is a model input. The tests
compare failure and rollback for that case, not the VM panic payload.
Guest compilation and host execution remain outside the universal proof.
