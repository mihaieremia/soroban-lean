# Check implementation dependencies with a contract invariant

Run from a [primed checkout](quickstart.md) with a trusted, locked Cargo
workspace. Strict verification runs offline unless you configure a provider.

```bash
export SRBL_HOME="$PWD"
srbl repo --workspace ./contract --spec invariants.json --strict
```

The command creates a new run under `.srbl/runs` and prints its directory.
Use `--out` for a specific fresh location. An incomplete check returns **3**.
A failed requirement, changed inputs or tool error retains its own exit code.

Each package's detected SDK and host versions, selected toolchain and
semantics disposition are described in [SDK versions](sdk-versions.md).

Strict verification currently **cannot issue an end-to-end pass**. The production
host and SDK implementation certificates are open. An accepted model or source
proof can still be inspected and replayed separately. An input is a trusted
build project and may execute Cargo build scripts.

## Reproduce the structured example

```bash
bash experiments/strict/replay.sh .srbl/strict-example
```

The [fixture](../../experiments/strict/Fixture.rs) initializes a persistent
address map of position records and a scalar supply. Its reader returns an
optional record. The [invariant](../../experiments/strict/invariants.json)
requires that supply equal the sum of all recorded balances. This example
exercises initialization and reads. It cannot certify contracts with additional
state transitions. The script requires the strict check and an offline replay
to agree on an incomplete verdict, and checks for positive evidence at each
supported layer. Allow several minutes for two isolated Lean builds per run.

Strict repository runs and offline replay each invoke Charon once per
selected package to populate the Cargo cache before the scored extraction.
The scan report retains the separate `dependency_preflight` diagnostic.
The artifact lives at `scan/<package>/preflight/contract.llbc`. It never
supplies a proof or substitutes for the scored native extraction. If
preparation fails, the ordinary scan still runs and records its own result.
Any differing dependency pins still fail comparison, including changes in
compiler-assigned declaration IDs.

## Read the evidence

| Artifact | Question it answers |
|---|---|
| `repository.md` | Which requirements and endpoints remain open? |
| `correspondence/report.json` | Which packages, scanned imports, claim scopes and dependencies contributed? |
| `correspondence/inventory-*.json` | Which SDK and host candidates exist in the Cargo dependency set? |
| `correspondence/0/macro/` | What did rustc expand for the first selected Wasm package? |
| `correspondence/0/schema.json` | Which types came from source, macro expansion and the compiled interface? |
| `correspondence/0/codecs/report.json` | Which generated type laws passed two fresh Lean builds? |
| `correspondence/0/native/bindings.json` | Which ABI positions have conditional native dictionary proofs? |
| `correspondence/0/guest-address/bindings.json` | Which positions have Wasm-target Rust Address conversion proofs? |
| `correspondence/0/native/Bindings.lean` | How are the actual generated codec definitions related to imported SDK theorems? |
| `correspondence/0/traits/report.json` | Which conversion templates have conditional equalities to the generated codecs? |
| `stateful/0/bindings/report.json` | What extracted code, call graph, storage operations and assumptions did the invariant use? |
| `stateful/0/proof/invariant.json` | Which model lemmas replayed and which implementation premises remain? |
| `correspondence/compiled/proof/report.json` | When source proofs exist, which two-U32 arithmetic claims transferred to Wasm? |

The inventory files are lexical candidates. Use the separate
[compiler configuration inventory](../verification/SEMANTIC_INVENTORY.md)
for active declarations. A contract's import list covers its entire module.
It does not establish that each import executes on every endpoint.

The proof levels range from discovery (L0) through a named model (L1),
checked model (L2), and source binding under stated dependencies (L3).
Further evidence is needed for SDK correspondence (L4), compiled execution
(L5), production host correspondence (L6), and independent end-to-end
verification (L7). Check each dimension separately. A conditional Wasm proof
can coexist with open SDK obligations. A replay match includes the verdict,
so a match on an incomplete run is still incomplete.

See [contract invariants](contract-invariants.md), [macro resolution](macro-resolution.md),
[codec replay](codec-replay.md), and [proof reuse](theorem_registry.md).

## Link compiler candidates and check drift

To include typed SDK call candidates, regenerate the
[configuration matrix](../verification/SEMANTIC_INVENTORY.md) with
`--out "$SRBL_HOME/.srbl/sdk-index"` before starting the strict check.
The local index is optional. Its absence, stale content, or a feature
mismatch leaves the compiler lookup open. The scoped evidence is in
`correspondence/0/sdk-links.json`. Generated Env forwarding methods are
listed separately. A forwarding implementation can appear in the native
trait dictionary even when that endpoint never calls the corresponding
host import.

```bash
srbl report "$run" --strict --json
srbl replay --offline --evidence "$run" --out "$fresh"
```

The first command checks the recorded artifacts and compares source,
macro inputs and imported Lean file hashes against the current files.
A changed input returns 4. It does not rerun Lean. The second command
executes the proof workflow again. Replay checks each original LLBC
artifact's hash before accounting for Charon's absolute output filename.
The normal comparison retains the other Charon options, call graph, bodies,
theorem statements and assumptions. A changed verdict returns 4.

For the supply fixture inspect
`stateful/0/proof/invariant.json` under `storage_composition`. This model
connects generated storage actions for both extracted method shapes to
the supply predicate. Its history theorem covers the initializer and
reader in a fixed context. Scope and assumptions are in the same report.
See also [typed storage bindings](typed-storage-bindings.md).

The separate `SupplyBinding.edit_history` theorem instantiates the reference
ledger with the generated address, record and key codecs. For injectively
projected addresses it preserves reconciliation across batches of edits
and relates the supply delta to committed receipts. The edits are abstract.
Each Rust mutator still needs its own simulation theorem.

To independently regenerate this proof from a fixture run and check that
substituting rewards for balance fails, use a fresh output directory.

```bash
python3 -B experiments/strict/history.py .srbl/strict-example/run .srbl/history-check
```

See the [SDK and storage roadmap](../verification/SDK_STORAGE.md) for the remaining acceptance gates.

## Native primitive and optional values

A single SDK 30.0.0 dependency, the pinned Linux x86_64 extraction tools
and a replayed ABI model enable native dictionary checking. The runner
uses the [native SDK checker](../../experiments/sdk-val-extraction/README.md)
in the trusted Soroban Lean checkout. It reuses Cargo dependencies in
`.srbl/strict-build/native-sdk30` and independently re-extracts and checks
the SDK twice. Allow additional time on a cold build.

Inspect `strict.packages[package].native_codec`. Each argument or return
position has a conditional theorem or an open reason. Multiple positions
with the same codec reuse one specialization. Unit, Boolean, signed and
unsigned 32-bit primitives are supported, as are optional values of the
three non-unit types. On a missing prerequisite or a changed proof, the
native stage stays open and records a diagnostic.

These theorems relate native SDK conversion methods to generated codecs
on encoded values. A separate simulation proof must establish which
implementation the extracted endpoint actually invokes. The host,
compiled execution and contract-level correspondence remain open.

### Address arguments and results

Inspect `strict.packages[package].guest_address` alongside `native_codec`.
The [Address checker](../../experiments/sdk-address-extraction/README.md)
uses Wasm-target Rust extraction. The registry fixture links the direct
`read` argument to `AddressProof.sdk_address`. The output `Option<Position>`
requires its own conversion proof and remains open. A conditional result
does not certify compiled Wasm or the production object table.
