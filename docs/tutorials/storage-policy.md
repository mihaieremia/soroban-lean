# Check generated drafts against extracted methods

Use a trusted checkout with the [installed wheel and primed toolchain](quickstart.md).
From the repository root, run the storage example end to end.

```bash
work=$(mktemp -d)
python3 scripts/compat/storage_policy.py --write-bridge "$work/storage-bridge.json"
srbl stateful --manifest examples/storage-contract/srbl.json \
  --bridge "$work/storage-bridge.json" --out "$work/stateful" --json
jq '{status, package, endpoints, sha256, theorem_types}' "$work/stateful/stateful.json"
```

The [command](../../cli/srbl_core/stateful.py) checks the v1 project with
coverage and statement locks, rebuilds both Rust inventories and runs a
fresh native scan against the same Wasm digest. It generates typed drafts,
compiles the project proof, imports it into a fresh Lean module and checks
the supplied bridge against the generated structures. The output includes
the native and audit references for every role. The storage example checks
16 obligations across three structures.

## Bind another project

Start with a working v1 manifest with a statement lock. Run `srbl scan` and
`srbl plan` to see which typed drafts the contract supports. Supply a JSON
bridge with these fields. Relative file names resolve from the manifest
directory, even if the bridge JSON lives elsewhere.

| Field | Meaning |
| --- | --- |
| `format` | `srbl-stateful-bridge-v1` |
| `module` | A fresh simple Lean module name imported by your bridge proof. |
| `proof` | A second project Lean file containing adapter definitions and theorems. |
| `requirements` | The [policy requirements](policies.md) array file, or JSON `null` for inferred drafts alone. |
| `drafts` | One binding per entry in `plan/plan.json` under `typed_drafts`, in order. |

Each entry names the generated template, an alias for its structure, a
local theorem and the local definitions implementing its source roles.
For example, the first entry from the storage bridge is

```json
{
  "template": "read-after-write",
  "alias": "ReadBackDraft",
  "theorem": "StoragePolicy.readBack",
  "adapters": {
    "read": "StoragePolicy.read",
    "write": "StoragePolicy.write"
  }
}
```

Import the configured module and prove the named alias applied to your
types, observations and adapters. See the [complete Lean file](../../examples/storage-contract/additional/StoragePolicy.lean).
Additional parameters must have a synthesizable `Nonempty` instance.
The checker rejects extra proof premises. It inspects the elaborated
theorem type to confirm the alias and the adapter at each role position.
Each adapter must reference the corresponding public method in the
extracted `Funs` module directly. An attributed requirement must generate
a typed draft and name the same theorem. No prior scan or proof report
can substitute for the fresh run.

A `checked` result covers the proposition instantiated with the supplied
Lean adapters. A direct reference establishes a dependency. The adapter's
use of the result, codec, observations and state projection remain part of
the formal specification. Inspect `drafts[].bindings` for each method's
`correspondence_gaps`. In particular, an adapted Rust call graph and opaque
SDK calls still require assumptions. The command leaves native and
production host correspondence open. It reports incomplete evidence with
exit 3, input or tool errors with exit 2, and writes a digest only on success.
The digest binds the proof inputs, generated draft text, implementation
fingerprint, models, assumptions and theorem types. For a repeated workspace
check, supply `manifest` and `bridge` in the package entry of a
[`srbl pipeline` plan](pipeline.md).

## Replay the bundled storage example with controls

The wheel must contain the same storage example as the checkout.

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
