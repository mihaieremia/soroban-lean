# Check all three generated storage drafts

Run from the root of a trusted checkout using the [installed wheel and primed
toolchain](quickstart.md). The wheel must contain the same storage example as
the checkout.

```bash
export SRBL_BIN="$(command -v srbl)"
work=$(mktemp -d)
python3 scripts/compat/storage_policy.py --out "$work/check" --controls
cat "$work/check/summary.json"
```

The [runner](../../scripts/compat/storage_policy.py) verifies the packaged
example in a fresh directory, including Rust extraction, generated Lean
comparison, the existing reviewed statement lock and Wasm samples. It scans
that same contract, checks the artifact digest and passes the
[attributed policy](../../examples/storage-contract/additional/StoragePolicy.json)
to `srbl plan`. For each endpoint it checks both the native method in
`plan/plan.json` and the audit method in `demo/verification/report.json`.
These come from different builds.

The runner imports the verified example proof and appends the generated
`plan/TypedDrafts.lean.in` unchanged in `GeneratedPersistence.lean`. It
selects each structure by template and plan position. The
[Lean bridge](../../examples/storage-contract/additional/StoragePolicy.lean)
constructs all 16 fields for each contract ID. The summary records the
obligations and seven theorem type digests. The check is automatic and
leaves existing locks and approval records unchanged.

| Generated template | Theorem | What Lean checks |
| --- | --- | --- |
| `read-after-write` | `StoragePolicy.readBack` | A successful write commits the supplied value and the extracted getter returns it. A failed write preserves the observed cell. A concrete write of 7 succeeds. |
| `typed-slot` | `StoragePolicy.typedSlot` | An empty store starts without a limit. A writable footprint allows a write of 7. Reads, writes and announcements preserve the slot type and leave the cell unchanged on failure. |
| `storage-persistence` | `StoragePolicy.checked` | A successful write updates persistent `LIMIT`, preserves every other slot and survives any finite sequence of edits to other slots. Failure restores the snapshot. A concrete write witnesses success. |

The SDK adapter returns only the status from the public write and
announcement. The bridge calls those extracted methods for status and
uses their extracted cores with `HostBridge.runAtomic` to capture the
post-call state. `StoragePolicy.endpoints` checks the public write and the
next public read. `StoragePolicy.laterRead` checks the public getter again
after unrelated edits. `StoragePolicy.denied` exercises a read-only
footprint, and `StoragePolicy.restored` proves rollback on every modeled
write error.

For read-back and slot typing, `cell` distinguishes malformed data
(`none`), absence (`some none`) and a stored u32 (`some (some value)`).
The persistence template uses a simpler observation that maps missing and
differently typed cells to `none`. The bridge merges non-success outcomes
into one error. The fixed context excludes expiry, upgrades and codec
changes. Other-slot edits are abstract storage changes, without any
assumption that each edit is a realizable SDK call.

With `--controls`, the runner changes a copied success field to require an
absent result and checks that Lean rejects the proof. It also inlines the
write core in a separate copy. The latter still satisfies the field proofs
but fails the direct reference check for the public entry point. Inspect
`wrong-result.log`, `missing-root.log` and `checked.log`.

A successful run concerns this example's audit adapter with the modeled
storage and transaction semantics. Compiler, native SDK and deployed host
correspondence remain separate. The Wasm calls are samples.
