# srbl command guide

Run [automatic source verification](../docs/tutorials/automatic.md) with
`srbl verify --auto --workspace . --jobs 2 --json` on a primed workspace.
Use [generated storage proofs](../docs/tutorials/storage-auto.md) for a
supported locked project. Existing `srbl verify --manifest` workflows retain
their native tests, Wasm regressions and explicit theorem locks.

[Install and run a proof](../docs/tutorials/quickstart.md) · [Your contract](#bring-your-own-contract) · [Requirements](#plan-and-check-a-requirement) · [CI review](#require-a-reviewed-evidence-record)

`srbl` builds Stellar contracts, translates supported Rust into Lean and checks
the properties you register. The default workflow is local and provider-free.
Use trusted workspaces because builds and tests execute project code.

## One-line install (macOS & Linux)

```bash
curl -fsSL https://raw.githubusercontent.com/mihaieremia/soroban-lean/main/install.sh | sh
srbl doctor
```

## Run your first proof

After [setup](../docs/tutorials/quickstart.md), try the fee example from the
Soroban Lean checkout.

```bash
export SRBL_HOME="$PWD"
srbl demo fee --json
```

Open `verification/report.md` under the returned run directory. The JSON
includes the property, evidence scope, review status and repeat command.

## Local development wheel

The [qualification workflow](../.github/workflows/qualify.yml) checks repeat
builds and runs the installed CLI. Build from the complete repository with
Python 3.10+ and GNU patch. Run the following in a fresh virtual environment.

```bash
work=$(mktemp -d)
bash scripts/compat/wheel.sh "$work/wheels"
python -m pip install --no-deps "$work"/wheels/srbl-*.whl
srbl demo --json
```

| Command | Output to inspect |
| --- | --- |
| `doctor` | Tool versions and compatibility |
| `pipeline` | [Workspace coverage, repeated checks and aggregate receipt](../docs/tutorials/pipeline.md) |
| `stateful` | [Generated stateful drafts checked against project adapters](../docs/tutorials/storage-policy.md) |
| `start` | Workspace inventory, draft plan and open questions |
| `scan`, `extract` | Translation attempts, generated Lean and external bindings |
| `plan`, `assist`, `propose` | Candidate requirements or advisory text |
| `host` | [Protocol 30 import inventory and model aliases](../docs/MODEL_COVERAGE.md#inspect-host-imports) |
| `scalar` | [Nested u32 formulas and checked counterexamples](../docs/tutorials/formulas.md) or [rounded fees](../docs/tutorials/consumer.md) |
| `qualify` | [Two automated offline checks and a comparable receipt](../docs/tutorials/qualification.md) |
| `prove`, `statements` | Checked candidate proofs or proposed statement locks |
| `verify`, `suite` | Contract or multi-contract reports and logs |
| `check`, `explain`, `review` | Scoped evidence, missing obligations and unsigned review draft |
| `bundle`, `recheck` | [Offline reproduction](../docs/tutorials/offline-bundle.md) for the canonical fee project |
| `bench` | [External property panel](../benchmarks/recheck/README.md) with three pinned projects |

Use `srbl COMMAND --help` for options. Use `--json` for automation and a
fresh directory for every `--out`.

## Bring your own contract

Set `SRBL_HOME` to the Soroban Lean checkout. In your Cargo workspace,
start with a committed lockfile and select the package you want to check.

```bash
srbl start --workspace . --package my-contract --non-interactive --json
```

Replace `my-contract` with the Cargo package name. Omit `--package` to
inventory all packages. A draft returns **exit 3**. Inspect `plan.json`,
`scan/report.json` and the draft files in the reported run directory.
Supply `--previous PATH/plan.json` to compare revisions. A written goal
document such as [the storage goals](../examples/verification/storage.goals.json)
can be supplied with `--goals`.

Use `--features my-contract/feature`, `--no-default-features` or
`--all-features` with `start` and `scan` to select the Cargo configuration.
Read `members`, `package_counts`, the lockfile hashes and package or endpoint
`blockers` before interpreting translation coverage. A failed build leaves
its ABI size unknown. Confirm the same feature selection separately in
the production and audit builds before using a v1 manifest.

For recognized ABI and effect patterns, `typed_drafts` includes the source,
assumptions, binders and obligations. Review the generated
`TypedDrafts.lean.in` next to the draft manifest. These propositions describe
abstract functions. The current patterns cover documented capped fees,
persistent write and read pairs, and a limited storage invariant. Check the
shared key, initialization and all preservation cases against the actual
contract. Ambiguous patterns require a written requirement.

1. **Check coverage.** Read the endpoint inventory. A translated endpoint
   has generated code. An endpoint marked `adapter_required` needs additional
   modeling. Inspect opaque calls, dependency overrides and unsupported paths.
2. **Create the audit workspace.** Run `srbl init --soroban-lean "$SRBL_HOME" --package my-contract`.
   Inspect the new `srbl.json` and setup instructions. For custom layouts,
   see `srbl init --help`.
3. **Translate.** Run `srbl extract --out .srbl/first-extraction`. Add the
   generated Lean files and implement the required external bindings.
   The [storage example](../examples/storage-contract/README.md) shows a binding.
4. **Define the requirement.** Register a rule with its theorem, or an invariant
   with initialization and a preservation theorem for each listed endpoint.
   Add a Wasm regression and [review the statement](#plan-and-check-a-requirement).
5. **Verify.** Run `srbl verify --require-coverage --json`. Compare the compiled
   interface with the mappings in `report.json`. Read each theorem to determine
   what the proof constrains.

For a separate inventory use `srbl scan --workspace . --out .srbl/inventory`.
Repeat `--package` to select more than one crate. Use `--soroban-lean` for the
SDK shim or `--adapter` for an existing audit manifest. The report identifies
extraction-only dependency changes and sibling methods left opaque.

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
output directory must be new. Use the [pinned locks](../docs/tutorials/quickstart.md#prime-the-fee-example).

```bash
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

Run `srbl assist` to preview a session or `srbl propose` for a single
property. [Advisory sessions](../docs/agent/README.md) explains what leaves
the machine when you opt in to an external provider and how to resume work.
Use `srbl doctor --providers` to see which integrations are available.

For a standalone rule, [derive a proof from a signature](../docs/tutorials/formal-spec.md)
with `srbl prove --auto --signatures PATH --inventory PATH`. Use
`statements --formal-goals PATH --signatures PATH --inventory PATH` to
create a candidate statement lock and formal binding. Pass that binding to
`check` or `qualify` with `--formal-spec PATH`. A successful check establishes
the supplied Lean theorem under the reported assumptions.

For a fixed statement, put an indented `srbl_hole` in a copy of the proof.
With a statement lock or separate signatures, `--auto --template PATH`
tries local tactics without sending code to a provider.
Use `srbl prove --help` for bounded tactic attempts. The command keeps a
passing candidate separate from the original proof.

### Experimental: provider-written proof bodies

By default a provider in the proof stage only picks whitelisted tactic keys.
Two opt-in paths let it return Lean tactic text for a frozen statement:
`--freeform-proofs` on `srbl run`/`srbl repo` (after the tactic phases of
`--auto-repair`) and `srbl prove-open --reviewed DIR`, which retries frozen
claims of a `prove-reviewed` run and writes a separate `open-proofs.json`.
Provider text never touches the statement. It is screened first (no `sorry`,
`admit`, `axiom`, `opaque`, `unsafe`, `implemented_by`, `set_option`,
commands, declarations, strings or block comments), then Lean checks it in a
fresh process, the theorem and module axiom audits admit only `propext`,
`Quot.sound` and `Classical.choice`, the elaborated statement type must equal
the frozen one, and a clean replay from scratch must pass before credit. A
rejected or failing body leaves the claim open with the Lean error.

Use `srbl statements --manifest srbl.json --out .srbl/review` to check the Lean types before locking them. Once reviewed, put the candidate `theorems.lock.json` in your project and set `"statement_lock": "theorems.lock.json"` in the manifest. Changing a theorem’s type then fails the check. The lock covers its elaborated type. The report tracks other proof inputs separately.

## Require a reviewed evidence record

The following steps cover `srbl verify` and its v1 review format. For
`srbl check`, use the separate [v2 review procedure](../docs/verification/REVIEW.md).
The v2 scoped checker recognizes the bundled fee goals and the
[scalar rule templates](../docs/tutorials/consumer.md). Use `verify` and
`suite` for other project-specific manifests.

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

The [lending pilot](pilots/net-settlement.json) specifies a two-settlement
check. It requires project-specific proofs and a regression missing from
the [public trial revision](../benchmarks/recheck/lending/README.md).

```bash
srbl suite --workspace /path/to/rs-lending-xlm \
  --manifest cli/pilots/net-settlement.json --out .srbl/net-settlement
```

The checkout needs the named proofs and regression. The pilot regenerates Lean in a scratch copy and compares it with the original files. Its call graphs show the extracted Rust root for each endpoint and where the graph reaches an opaque call.

A suite can add a `compiled_replay` stage for a pinned Wasm. Its local driver receives the fresh Wasm path and a new output directory. Set the Wasm hash, Talos revision, decoder, host version, protocol, and case counts in the manifest. The driver writes `compiled-replay/report.json` with its theorem names, trusted components, and open obligations. A changed pin or a failed replay fails the suite. The report labels a passing replay as bounded evidence.

## Find the evidence

- `srbl discover --wasm contract.wasm` lists public endpoints. Pass `--rust-inventory` with the file from a run to see their static Rust calls.
- Set `"wasm_trace": true` if your test records calls to `SRBL_WASM_TRACE`. Each JSON array entry has an `endpoint`, `args`, and `result`. The storage example records what three reads returned around two writes.

## Test the installed CLI

From the repository root with the wheel environment active, run
`python -I scripts/compat/installed.py --portable`. For the complete Linux
suite, follow the [qualification setup](../docs/verification/QUALIFICATION.md)
and omit `--portable`. The authenticated provider test stays disabled.

The [arithmetic evaluation](../benchmarks/evals/README.md) checks known
correct and incorrect implementations. The [example tests](test_examples.py)
also exercise storage, event and authorization properties. A proof failure
leaves a claim open until a separately checked negation establishes it is false.

[Tool versions](compatibility.json) · [Roadmap](ROADMAP.md) · [Documentation](../docs/README.md)
