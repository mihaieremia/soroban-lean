# Stellar Increment

For a live instance with an absent COUNTER or a u32 below its maximum,
the [checked proposition](Proof.lean) equates the return and the committed
counter to the prior value plus one, using zero for absence. The proof
records the request to extend the instance lifetime with threshold 50 and
target 100. Actual ledger expiration remains a host question.

The [pinned SDK example](https://github.com/stellar/soroban-examples/blob/53536cff84f45f2a436f00afd3a9e7eb208cc783/increment/src/lib.rs)
has an [upstream client test](https://github.com/stellar/soroban-examples/blob/53536cff84f45f2a436f00afd3a9e7eb208cc783/increment/src/test.rs)
for the first three return values. The [panel](../../panel.lock.json) also
requires committed state and a success witness. This case is an example,
with independent review pending.

## Reproduce

Use the installed wheel and the [registry prerequisites](../../registry/README.md).
The panel directory must contain `stellar-increment/source.tar`. Prime Cargo
dependencies including SDK 30 testutils and the Aeneas Lake dependencies of
`examples/storage-contract/lean`. Set `AENEAS_HOME` and select the locked Rust
toolchain. The runner uses that existing Lean workspace for dependencies.
From the Soroban Lean checkout, with the wheel environment active, run

```bash
export SRBL_BIN="$(command -v srbl)"
python3 benchmarks/external/increment/run.py --panel .srbl/panel/frozen \
  --out "$(mktemp -d)/increment"
```

The runner uses a new directory, checks the Git archive and source hashes,
and keeps Cargo offline. It leaves the original checkout and archive alone.
The [observer](observe.rs) runs in a separate crate with the upstream package
identity to reuse the original Cargo.lock byte for byte. It imports the
fresh optimized Wasm and reads the instance store independently after each
call. The CLI scan builds an unoptimized artifact for inventory. The observer
uses only the separately rebuilt 570-byte release artifact whose SHA-256
must equal the panel digest.

## What to inspect

- `scan/report.json` links the dispatcher to the native root and records ten
  opaque calls. `slice.txt` contains three unchanged declarations from the
  generated Funs.lean, covering COUNTER.SYMBOL, COUNTER and increment. A
  pinned digest rejects changes before the runner assembles `Root.lean`.
- [Bindings.lean.in](Bindings.lean.in) elaborates the same generated text
  twice. The return interpretation keeps the Aeneas result type. Its unit
  writes carry no state. The second uses StateT over that result, records
  the written value and TTL request, and lifts the same Aeneas checked
  addition. Both check the symbol name. The proof equates the return values
  on the stated domain. Successful host commit is an explicit assumption.
- `root.log` and `proof.log` contain the Lean audits and emitted theorem
  types. [subject.json](subject.json) lists assumptions and regression
  digests of the elaborated types. These digests were recorded from the
  checked declarations and carry no reviewer approval. `no-write/proof.log`
  is an expected failure with the stateful write replaced by a no-op.
- `wasm.log` records absence, 1, 41 and the largest representable predecessor.
  Inputs after the first two calls are seeded explicitly. Observations sample
  actual Wasm behavior. They do not prove full export correspondence.
- `summary.json` includes the source map, inputs, artifact digests, status
  and review requirement. Run the checks afresh when reviewing a change.
