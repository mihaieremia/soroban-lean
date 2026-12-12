# Reconcile two counters

From the repository root with the [CLI prerequisites](../../cli/README.md) installed, run the suite with a fresh output directory.

```bash
CARGO_BUILD_JOBS=6 srbl suite --workspace examples/two-contract \
  --manifest examples/two-contract/suite.json --out .srbl/two-contract
```

[Mirror.sync](mirror/src/lib.rs) calls [Meter.add](meter/src/lib.rs). Meter writes first. Mirror then checks the cap and either records the same total or rejects the call.

The [regression](mirror/tests/reconcile.rs) registers both freshly built Wasm artifacts and reads both counters after each call.

| Delta | Cap | Expected result | Meter and Mirror |
|---:|---:|---|---:|
| 7 | 12 | Success | 7 |
| 6 | 12 | Mirror rejects the pending total 13 | 7 |
| 5 | 12 | Success at the cap | 12 |
| 4,294,967,295 | 4,294,967,295 | Meter addition fails | 12 |

The [Lean model](lean/Reconcile.lean) uses SorobanLean's atomic transaction semantics. It proves exact successful updates, rollback for both failure paths, equality after every finite sequence starting with equal counters and the concrete trace above. The suite checks all five theorem types against the [lock](theorems.lock.json).

The proofs apply to a handwritten model of these two counters. They assume that every sync uses the same Meter, all writes happen through sync, and neither instance expires or changes implementation. The model omits resource charges and other host failures. The Wasm calls give concrete observations. This example does not extract Rust or prove equivalence between the model and Wasm.
