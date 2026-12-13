# Derive a persistent storage proof from extracted methods

Use a [primed checkout](quickstart.md) and a trusted, locked v1 project.
From the repository root, run the storage example with a fresh output directory.

```bash
work=$(mktemp -d)
srbl stateful --auto --manifest examples/storage-contract/srbl.json \
  --out "$work/storage" --json > "$work/result.json"
jq '{status, scope, correspondence, endpoints, sha256,
     roots:.automatic.bindings, equations:(.automatic.theorem_types | keys)}' "$work/result.json"
```

This checks the existing v1 proofs first. The additional generated proof
imports the extracted Lean functions and model libraries independently of
the project's proof file. It needs no per-method bridge JSON, hand-authored
draft proof or external agent. It still needs an audit crate, the SDK
external models and a working v1 verification project.

## Supported inputs

The native scan must produce both `read-after-write` and `typed-slot`
[drafts](../../cli/srbl_core/drafts.py). These require a unique persistent
`get_K() -> Option<u32>` and `set_K(value: u32)` pair. An optional third
method `announce_K(author: Address, value: u32)` checks authorization and
publishes an event. Every ABI method must participate. Each mutating
wrapper must call one local core returning the next modeled environment.
The audit Aeneas file must contain one namespace and one short symbol
constant. The native extraction must contain the same top-level symbol
name and literal. This syntactic check cannot establish how native calls
use the symbol. The generated proof checks a single u32 codec keyed by
that symbol in the audit model.
Unsupported shapes or failed Lean proofs cannot earn a receipt.
For other layouts see the [explicit bridge workflow](storage-policy.md).

## Inspect the evidence

Read `StorageAuto.lean` for the generated proof, `SrblStorageDrafts.lean`
for both structures and `SrblStatefulProof.log` for the elaborated theorem
types and axiom check. In the example the two structures cover 11 fields.
The report also binds 14 supporting theorem types in
`automatic.theorem_types`.

* Lean checks the extracted getter and write core against the independently
  specified persistent codec and HostBridge operations. It checks the public
  setter's status against its actual stateful core.
* Successful writes preserve other slots. The public getter returns the
  committed value immediately and after any finite sequence of edits to
  other slots in the same context. A failed write restores the full modeled
  environment. Read-only and writable footprints supply concrete denied
  and successful cases.
* The optional announcement proof checks its core against authorization
  followed by event emission. It checks the extracted wrapper's status,
  rollback on denied authorization and the exact appended event on success.
  No announcement may change the observed persistent cell.

The statement covers the audit extraction under the SDK and transaction
model. Public mutators return only a status, so the state comes from
running the extracted core with `HostBridge.runAtomic`. The bridge combines
non-success outcomes into one error. The initial storage is empty and the
context excludes expiry or upgrades. The native SDK call graph, compiler,
Wasm execution and deployed host correspondence remain open. See
`drafts[].bindings` for the specific obligations and `assumptions` for
project assumptions. A checked proof establishes these formal properties
without confirming that they capture business intent.

## Repeat the check

For [workspace qualification](pipeline.md), set the package's `bridge` path
to a JSON file containing only `{"format":"srbl-storage-auto-v1"}`.
The pipeline compares two fresh receipts. It reports adapter scope.

```bash
export SRBL_BIN="$(command -v srbl)"
bash scripts/compat/storage_auto.sh "$work/controls"
```

The [runner](../../scripts/compat/storage_auto.sh) also changes the expected
storage key and wrapper status in separate copies of the generated proof.
Lean must reject both changes.
