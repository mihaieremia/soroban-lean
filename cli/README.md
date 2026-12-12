# srbl

`srbl` runs the Rust build, Wasm tests, Aeneas extraction, and Lean proofs for a Soroban contract. The report shows what passed and what the proofs assume. Verification runs locally.

## Run your first proof

You’ll need Python 3.10+, Cargo, Stellar CLI, and Lake. Download the [pinned Aeneas bundle](https://github.com/AeneasVerif/aeneas/releases/tag/nightly-2026.11.12-0d21a9e) and set `AENEAS_HOME` to the directory containing `aeneas` and `charon`. The [toolchain matrix](compatibility.json) lists the versions used in CI.

From the Soroban Lean checkout:

```bash
pipx install ./cli
srbl doctor --manifest examples/fee-split/srbl.json
srbl verify --manifest examples/fee-split/srbl.json --require-coverage
```

Open `report.md` in the run directory printed by `srbl`. It sits next to `report.json` and the build logs. Use `--json` in CI or an agent session.

The [CI workflow](../.github/workflows/srbl.yml) packages the tested wheel with its checksum and both example reports after the tests pass.

## Local development wheel

The [verification guide](../docs/verification/README.md) covers the additional commands in this checkout. Build from the complete repository with GNU patch available and prime the [offline examples](../docs/verification/DEMO.md) first. Use a fresh output directory for each run.

```sh
export SRBL_HOME="$PWD"
srbl demo fee --json
srbl start --workspace examples/storage-contract/contract --goals examples/verification/storage.goals.json --non-interactive --json
```

A draft returns exit 3. Inspect the package inventory, unresolved requirements and generated files before adapting them. The scoped fee policy and the three external property checks have fixed subjects. Other contracts need their own signatures, bindings and proof review. The established workflow below remains available.

## Bring your own contract

Run `srbl scan --workspace /path/to/repo --out /tmp/contract-scan` to find the endpoints before writing a proof. It builds each Cargo contract with the workspace lockfile, reads the Wasm interface, and tries to translate the exported Rust methods, including dependency methods called directly by the generated dispatcher. Repeat `--package` to select contracts. Add `--soroban-lean /path/to/soroban-lean` to try the SDK shim, or `--adapter srbl.pool.json` to include an existing audit manifest with a package and registered endpoints.

Open the scan’s `report.json` for each endpoint’s Lean definition, opaque calls, or blocking build or extraction log. For an isolated trait method, the report also lists the sibling entrypoints kept opaque. `translated`, `translated_with_shim`, and `translated_with_adapter` identify where Lean generation succeeded. `adapter_required` marks endpoints left unresolved by the run. The report records lockfile hashes and any extraction-only dependency override. For known older `ethnum` versions, the scan retries the pinned dependency from a copy with a compatible Rust error constructor. Use `srbl verify` to check a theorem about a translation.

1. Run `srbl init --soroban-lean /path/to/soroban-lean` from your contract repo. Use `--package` if the workspace has several contracts. If your crate needs a custom audit build, create it first and run `srbl init --help` to point the manifest at it.
2. Run `srbl extract --out .srbl/first-extraction`. Add the generated Lean files and fill in the external bindings. The [storage example](../examples/storage-contract/README.md) shows what a binding looks like.
3. Add a Wasm regression and register your Lean properties in `srbl.json`. A rule names a theorem. An invariant names an initialization theorem and a preservation theorem for each listed endpoint.
4. Run `srbl verify --require-coverage`. That flag checks the mappings against the compiled contract’s public interface. Review the Lean statements to see what the proofs actually cover.

## Start from a Lean model

For an independent model with no Rust extraction, generate a standalone Lean workspace.
Choose `minimal`, `oz-token` or `oz-vault`. The wheel pins the library to the baseline
revision by default. Override with `--soroban-lean-rev` for another available revision.

```bash
srbl init --template oz-vault --contract-name my-vault --target-dir verification/aeneas
verification/aeneas/run.sh
```

This checks the supplied model. Connecting an actual Rust implementation requires
the contract workflow above. Both initializers preserve existing files.

The example runners delegate to `srbl verify --audit-check`, which also checks
the audit Cargo crate. Add `--all-features-test` to test the contract library with
all features enabled, as in the storage example.

## Plan and check a requirement

From `examples/fee-split`, try a second claim using the locally installed CLI. Each
output directory must be new. The first build resolves the example Cargo lockfile.

```bash
cargo generate-lockfile --manifest-path contract/Cargo.toml
srbl scan --workspace contract --out .srbl/inventory
srbl extract --manifest exact-fee.json --out .srbl/audit
srbl plan --scan .srbl/inventory/report.json \
  --rust-inventory .srbl/audit/rust-inventory.json --module FeeSplitAeneas \
  --requirements additional/requirements.json --out .srbl/plan
```

Open `plan.json` and review the requirement source, audit symbol, input order,
types, failure cases and opaque calls. Review any generated Lean before executing
it. This example already contains a complete proof in `additional/ExactFee.lean`.
Compare its checked type with the independently elaborated, reviewed proposition.

```bash
srbl statements --manifest exact-fee.json --out .srbl/types \
  --signatures .srbl/plan/Signatures.lean.in
srbl verify --manifest exact-fee.json --require-coverage
```

For a new project, omit `--requirements` to get an inventory and unanswered
questions. Supply an array like [requirements.json](../examples/fee-split/additional/requirements.json)
when the business rules are known. Select `--package` for multi-package scans.
Each entry names a rule ID, endpoint, source, statement and Lean theorem. The
`capped-fee` template assumes an Env, two u32 arguments and a net/fee pair.
`read-back` needs a read endpoint, a distinct `writer` endpoint and an explicit
`write_core` Lean name for a state-threading u32 setter. With `custom`, supply a
Lean proposition in `signature` or leave the question open. Confirm that scan
and audit inventory refer to the same project and revision. Generated types
remain drafts until checked.

Copy accepted rule objects into the manifest. For an invariant, supply the
initialization and preservation proofs separately. Review `Signatures.lean.in`
before proof search. Supply a trusted proof skeleton with one indented
`srbl_hole` to `prove --signatures PATH`. The checker compares each accepted
candidate with the reviewed proposition definitions and any existing lock.
Adopt the candidate only after reading it, then use `statements --signatures PATH`
to compare the complete checked file before creating a lock. A plain template
may require case splits or domain lemmas beyond the supported tactics.

Planning is offline by default. Selecting a provider for `plan` sends the
serialized plan, including paths, endpoint information and requirements.
The optional response is written to `draft.txt` separately. No provider
approves a requirement or updates a lock.

## Review a proof with an agent

Use `srbl propose` to draft a theorem. It can print an offline prompt or call Claude, Codex, Antigravity (`agy`), or Grok. Run `srbl doctor --providers` to see which are available. Choose `--provider grok-cli` to use your Grok Build login, or `--provider grok` for the API with `XAI_API_KEY` and `--model`. [Grok Build sign-in](https://docs.grok.com/build/overview)

Already happy with the statement? Put an indented `srbl_hole` in a copy of the proof and run `srbl prove --help`. It checks suggested tactics in Lean and keeps the failed attempts so you can see what went wrong. It writes any passing candidate separately for review.

Use `srbl statements --manifest srbl.json --out .srbl/review` to check the Lean types before locking them. Once reviewed, put the candidate `theorems.lock.json` in your project and set `"statement_lock": "theorems.lock.json"` in the manifest. Changing a theorem’s type then fails the check. The lock covers its elaborated type. The report tracks other proof inputs separately.

## Require a reviewed evidence record

A successful single-contract verification writes `evidence.json` with the
checked statements, helper references, candidate roots, assumptions, fingerprints
and open questions. Reference matches help the reviewer locate the computation.
They cannot establish semantic correspondence on their own.

1. Copy the nested `review` object into a separate file such as `reviewed.json`.
2. Leave its inputs untouched. Record the reviewer, explain each property's
   `correspondence`, and set its `witness` to a checked theorem reference such as
   `{"theorem":"StorageContractProof.set_core_can_succeed"}` or a justified
   `{"not_required":"The statement proves success for every input."}`.
   Explain every entry in `obligations`. Keep unresolved cases open.
3. Run `srbl verify --review reviewed.json`. This requires a statement lock
   and complete endpoint mappings. It rejects changed inputs and incomplete
   dispositions. Inspect `changed` and `unresolved` in the evidence output.
   Reviewer names and explanations are recorded declarations. Approval authority
   and the soundness of the explanations belong to the project's review process.

## Check contracts together

The [two-counter project](../examples/two-contract/README.md) runs from this
checkout and includes both commit and rollback cases.

The [lending pilot](pilots/net-settlement.json) builds three contracts, checks two consecutive settlements in Wasm, and audits the Lean theorems for the modeled storage changes.

```bash
srbl suite --workspace /path/to/rs-lending-xlm \
  --manifest cli/pilots/net-settlement.json --out .srbl/net-settlement
```

The checkout needs the named proofs and regression. The pilot regenerates Lean in a scratch copy and compares it with the original files. Its call graphs show the extracted Rust root for each endpoint and where the graph reaches an opaque call.

A suite can add a `compiled_replay` stage for a pinned Wasm. Its local driver receives the fresh Wasm path and a new output directory. Set the Wasm hash, Talos revision, decoder, host version, protocol, and case counts in the manifest. The driver writes `compiled-replay/report.json` with its theorem names, trusted components, and open obligations. A changed pin or a failed replay fails the suite. The report labels a passing replay as bounded evidence.

## Find the evidence

- `srbl discover --wasm contract.wasm` lists public endpoints. Pass `--rust-inventory` with the file from a run to see their static Rust calls.
- Set `"wasm_trace": true` if your test records calls to `SRBL_WASM_TRACE`. Each JSON array entry has an `endpoint`, `args`, and `result`. The storage example records what three reads returned around two writes.
- Run `SRBL_E2E=1 python3 -m unittest discover -s cli` to test an installed CLI. Set `SRBL_BIN` if needed. Add `SRBL_LIVE_PROVIDER=codex` and `-k test_live_provider` for one live proof attempt. Set `SRBL_LIVE_MODEL` for Grok. The live test sends the public fee proof and Lean diagnostics to that provider.

The evals plant four bugs in the example contracts. Each bug leaves the native and Wasm samples passing. `srbl` regenerates Lean from the changed Rust, checks that the original property fails, and checks a counterexample against the mutated code.

| Planted bug | Property checked |
| --- | --- |
| Fee split creates value | Net amount plus fee equals the input |
| Setter commits the wrong value | The next read returns the exact committed input |
| Announcement emits the wrong payload | Success appends one event with the expected contract, topic, and value |
| Announcement skips its guard | Denial fails without committing state or events |

[Roadmap](ROADMAP.md)
