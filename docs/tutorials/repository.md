# Verify a repository in one command

Use an [installed CLI and primed checkout](quickstart.md). Only use a trusted
Cargo project. Discovery and extraction compile code from the workspace.
Choose a fresh output directory outside the project.

```bash
export SRBL_HOME="$PWD"
work=$(mktemp -d)
srbl repo --workspace "$workspace" --out "$work/run" --json > "$work/result.json"
```

The workspace defaults to the current directory. Discovery stops at each
topmost Cargo manifest and skips hidden directories, target directories,
node_modules and Python caches. Supply a specific workspace when there is
more than one Cargo root. A pre-existing Cargo.lock is required.

The command inventories methods, attempts inference and checks the resulting
requirements under bounded repair. It requires endpoint coverage and
defaults to offline mode. It can finish with open obligations when a method
is outside the supported language. Source patterns, [accounting rules](accounting_inference.md) and
[protocol observations](protocol.md)
describe the implementation. They cannot establish business intent.

## Add independent intent

Both inputs are optional. A specification can select a subset of methods.
Methods outside that scope remain visible and prevent full coverage.

```bash
srbl repo --workspace "$workspace" --design "$design" --spec "$spec" \
  --jobs 2 --out "$work/scoped" --json > "$work/scoped.json"
```

Use [typed predicates](typed_rule.md) and [mixed requirements](hybrid.md)
for independent claims. To reuse an earlier proof candidate, supply
`--previous "$work/run"`. An optional `--knowledge` directory stores proof
strategies. Every candidate still needs verification on the current subject.

Assisted and hybrid modes enable independent review. Implementation-derived
rules retain inferred intent, which can leave the overall run incomplete.
The [provider instructions](hybrid.md) cover recorded fixtures, isolation and
subscription limits. For approved production sources, follow the
[production authorization guide](provider_authorization.md) to pin the
workspace and package selection before using Claude Code. Use
`--synthetic-root` only for isolated synthetic fixtures. This command defaults to
two attempts, 20 requests, 120 seconds per request and 600 total provider
seconds. Local compilation and proof checking have separate time limits.

## Declare how a balance map should change

Inferred storage drafts describe what the code does. A code defect, such as
a flipped sign or a dropped write, yields a draft that matches the defect.
To check intended behavior, pass an independent `srbl-map-intent-v1`
document as `--spec`:

```json
{"format": "srbl-map-intent-v1", "intents": [{
  "id": "rebalance-moves-value", "endpoint": "map-ledger::rebalance",
  "map": {"field": "DataKey::Balances", "storage": "persistent"},
  "deltas": [{"key": "credit_to", "amount": "credit", "sign": 1},
             {"key": "debit_from", "amount": "debit", "sign": -1}]}]}
```

For every key `k`, the committed balance must equal the prior balance plus
the signed amounts of the deltas whose key argument equals `k`. Missing
entries count as zero. Keys and amounts name Address and integer arguments.
Each intent becomes a locked requirement on its endpoint. It is settled
against the endpoint's extracted map effects, including pinned helpers, under
every aliasing pattern of the Address arguments.
A checked intent is `checked_under_model`. A violated intent is
`refuted_under_model`, with a witness of arguments, prior map and key, and
the run fails with exit 1. Lean checks the claim or its negation in both
cases. An endpoint outside the supported subset leaves the intent open.
Production host correspondence remains an assumption of every verdict.
`--draft-intent` asks the provider for the same kind of relation from the
interface alone. Those rows are settled the same way and attributed to the
provider, not to you.

## Trace endpoints across modules

The built Wasm ABI defines the endpoint inventory. In `hybrid.json`, inspect
`repository.endpoint_index` by `package::method`. The source resolver follows
the compiler dispatcher span when available. Its fallback walks Rust modules,
literal path attributes and includes, and matches ABI signatures in recognized
`contractimpl` blocks. Ambiguous matches and macro expansions without a
unique literal body stay open. File and method digests pin the cited source.

The helper list follows static local calls transitively. A helper can appear
under several endpoints. Generated declarations, opaque bodies and external
calls are reported separately. Protocol observations describe possible
relationships in the cited code, including storage, accounting, authorization,
TTL and peer calls. They do not establish execution order across branches,
business intent or an invariant.

A conditional translation can expose a Lean method with opaque SDK
conversions or opaque direct helpers. Check its assumptions before use.
The original translation disposition stays visible. Neither the conditional
artifact nor a successful offline replay proves the behavior of an opaque call.

To exercise recorded discovery and replay with a nested contract, run
`bash scripts/compat/address-slot.sh "$work/nested" --nested` from the checkout
with the installed CLI on the search path.

## Understand a run

| Output | Use |
|---|---|
| `repository.md` | Read each requirement, its citation, assumptions and unresolved issues. |
| `repository.json` | Inspect disposition counts, uncovered methods and advisory protocol records separately. |
| `junit.xml` | Consume a test case per obligation in CI. Open and refuted obligations fail. Advisory cases are skipped. |
| `hybrid.json` | Inspect proof and review evidence, input identities and hashes of the three views. |
| `hybrid-session.json` | Find each attempt and its directory, including interruptions. |

A disposition shows the first blocking stage. For example, a checked proof
can still have `intent_open` after a dissenting review. `predicate_missing`
means that no supported rule was produced. `proof_open` can indicate an
unsupported translation, model limitation or unfinished proof. Inspect
diagnostics and the per-method checks in `hybrid.json`. A checked model
claim remains scoped to its assumptions. Production correspondence stays
separate. Advisory protocol suggestions never satisfy required coverage.

## Resume and reproduce

```bash
srbl status "$work/run" --json
srbl continue "$work/run" --attempts 3 --json
srbl report "$work/run" --json
srbl replay --evidence "$work/run" --offline --out "$work/replay" --json
```

Use `continue` for interrupted or incomplete sessions with unchanged inputs.
It retains earlier evidence and creates a restart directory. It uses the
original provider configuration and may make new requests in live mode.
`report` and `replay` select the latest attempt. Replay checks saved evidence,
reruns verification and compares claims, inferences and outcomes offline.
A matched replay can reproduce a failure or an incomplete verdict.

## CI

Use the verification process exit code as the gate. Exit 0 means satisfied,
1 indicates failure, 2 reports an error, 3 indicates incomplete coverage
or an unresolved check and 4 indicates changed evidence or inputs. Setup
errors and hard interruptions can precede report creation. Reading status
or a report successfully does not establish a passing verdict.

The full qualification workflow runs the following installed CLI check on
a synthetic quota contract. It requires zero provider requests, checks the
locked design requirement and compares all three views after offline replay.

```bash
bash scripts/compat/repository.sh "$work/ci"
```

## Select production contracts in a mixed workspace

Use one `--package` per selected Cargo contract. For example, with a
workspace containing two production contracts and a test mock, run

```bash
srbl repo --workspace "$workspace" --package vault --package factory --out "$work/production"
srbl replay --evidence "$work/production" --offline --out "$work/production-replay"
```

The report identifies selected and excluded contract packages. Endpoint
coverage is relative to that selection. Replay and continuation retain the
selection. Cargo still resolves the workspace and builds required dependencies.
When a contract imports Wasm at compile time, build those dependencies in
the order and at the locations expected by the project before verification.

## Direct persistent address keys

The repository workflow recognizes two shapes of straight-line methods with
an `Address` argument as a persistent storage key. A setter first calls
`require_auth()` on that address and writes its u32 argument. A getter
returns the stored u32 or zero. Other shapes remain outside this check.

After matching the ABI and ordered effects, the driver selects the original
Aeneas definition and interprets its SDK calls over an address-indexed ledger.
Lean checks authorization, the value written, preservation of other entries,
denial without commit and read behavior. The result is `checked_under_model`.
Inspect `stateful/address-*/report.json` and the adjacent Lean proofs.
This model assumes live entries, faithful codecs, an authorization decision
and successful storage access. It leaves VM behavior and production host
equivalence open.

For written state requirements, the provider proposes a typed predicate from
the text and ABI. It must agree with the extracted effects. A separate
review compares the claim to the requirement. An inferred rule or an open
review cannot confirm intent. Offline replay uses the saved responses.

Native u32 formulas can also omit intermediate bounds that follow from a
branch condition. For example, in `ifle(y,x,0,sub(y,x))` subtraction runs
only when x is smaller than y. Lean must then prove the unconditional
statement. Unprotected subtraction retains its precondition. Legacy manifest
statement generation is unchanged.

From a primed checkout with the installed wheel, run the synthetic
[Berth Planner](../../tests/fixtures/berth-planner/src/lib.rs) control.
It uses recorded proposals and reviews, checks all five
[written requirements](../../tests/fixtures/berth-planner/requirements.md)
and compares the original and replayed reports. No external account is needed.

```bash
work=$(mktemp -d)
bash scripts/compat/address-slot.sh "$work/berth"
cat "$work/berth/run/repository.md"
```

## Prove a reviewed projection offline

The experimental `prove-reviewed` command checks a supported functional
property against pinned repository evidence. The current source templates
target specific Blend and Comet method and helper definitions. A new
implementation or previously unseen hypothesis can require a new mapping.
The command does not translate arbitrary natural language into a theorem.

Use trusted evidence from the current CLI. For an older run, first regenerate
the extraction artifacts with `srbl replay --offline` and check for a matched
replay. A matched replay preserves the original verdict, including exit 3
for incomplete verification. Set `run` to the directory holding the refreshed
`hybrid.json` and `scan/report.json`.

```bash
srbl prove-reviewed --evidence "$run" --jobs 3 --out "$work/projections" \
  --json > "$work/projections.json"
```

If a separate discovery retry was recorded, pass its directory with
`--supplement`. The command checks the proposed `plan.json` against the
original plan and the supplemental `queue/router.json` offline. It sends
no requests. The parent verdict is unchanged.

Read `reviewed.md` for the strongest result per ABI method and
`coverage.json` for counts and remaining blockers. Each successful claim
has a frozen statement with source citations, assumptions, a proof and a
clean replay. Only trusted local templates supply Lean terms. An exact
reviewed hypothesis mapping allows credit for a specific projection of
the proposal. A separate source projection can have a proof even when
the proposed text remains open.

* A **source proof** checks the extracted method and the relevant local
  definitions under an explicit interpretation of their dependencies.
  Inspect the interpretation, including SDK types, state and error handling,
  before using the result. Proving a TTL request does not prove a particular
  expiry ledger.
* A **conditional check** depends on an incomplete implementation binding.
* A **model check** proves a statement about a separate mathematical model.
* **Open** means there is no successful replay for a supported projection.

The command returns 3 when any endpoint lacks a source proof. Even complete
projection coverage leaves the business specification, translation correctness,
Wasm execution and production host correspondence to separate checks.

### Blend and Comet trial

The 13 December 2026 trial used the production packages `pool`, `pool-factory`
and `backstop` from Blend revision `620c5c3024937e79131684685953cfb29ceaa657`
and both packages from Comet revision `ef4cbfad0a35202ad267c14d163d2f362995a8d3`.
The mappings were developed on these same revisions after discovery. These
are regression results. New inputs and new proposal wording need separate
evaluation.

| Repository | ABI methods located | Source proofs | Reviewed subset of source proofs | Model only | Open |
|---|---:|---:|---:|---:|---:|
| Blend | 47/47 | 7 | 4 | 13 | 27 |
| Comet | 33/33 | 10 | 4 | 7 | 16 |

Each source proof checks a specific property. For example, the Comet
`get_total_supply` theorem checks the default on a missing entry and the
request to extend TTL on a present entry. The Comet bindings use extracted
function bodies with a custom stateful SDK interpretation. Blend uses
Aeneas result types and quantifies over SDK operations. The `is_pool`
binding corrects parentheses in an external callback type. The extraction
used an ethnum compatibility adjustment recorded by the scanner.

The first Claude discovery runs produced 57 hypotheses. A separate bounded
retry on the remaining 23 produced hypotheses for all of them. Source review
supported 28. Eight have a reviewed source projection and the other 20 have
a model projection. The nine independent source projections have no review
credit. No external provider took part in Lean checking or offline replay.

Of the 63 methods without source proofs, 22 have only conditional SDK
conversion translations, 37 have conditional helper translations and one
has only a shim. The remaining three lack successful translation. Aeneas
reported an unexpected unit result for the Blend backstop constructor and
Comet factory initialization, and an enumeration expansion failure for
Blend pool admin acceptance. These categories use the strongest translation
available for each method and include the model-only endpoints.

### Check additional conditional projections

To compare with an earlier `prove-reviewed` directory, use the same evidence
and discovery plan for both runs. If the baseline used `--supplement`, pass
that same directory again.

```bash
srbl prove-reviewed --evidence "$run" --extended \
  --baseline "$work/projections" --jobs 4 --out "$work/extended" \
  --json > "$work/extended.json"
```

The baseline option requires the same source run and discovery plan. Each
previously checked theorem must pass fresh elaboration and replay with the
same frozen statement, proof inputs and Lean dependency hashes. A missing
or changed proof fails the comparison. The command keeps both directories
and never rewrites the original review or its verdict.

Extended mode includes additional conditional proof templates. Read each
frozen claim before relying on its result.

* Some templates prove how an extracted method uses the results of local
  helper calls. The helper behavior is a premise when its body is opaque.
* Generated SDK conversion dictionaries can be checked for matching types,
  locations and signatures. Round-trip behavior remains a premise.
* A conditional translation can add an unreachable panic terminator after
  a diverging SDK call in a copy of the compiler representation. Its
  receipt binds the original and the transformation. This requires a
  separate justification of the transformation and the SDK semantics.

The strongest result counts each endpoint once. `coverage.any_scope` reports
overlapping results such as a model theorem and a conditional check on the
same method. A model link pins the earlier frozen claim. It does not by
itself establish equivalence of the model and the complete implementation.

For recognized methods without a supported proposal, `functional.json`
contains local typed specifications and separate evidence checks. These
describe successful helper calls and result projections. The checker uses
the compiled ABI, Rust declarations and call edges. These checks do not
establish all branches, independent business intent or a Lean theorem.

### Extended trial on the same revisions

The extended runs preserved all 37 baseline proofs and replayed 77
additional conditional theorems. Some endpoints have multiple theorems.
The following counts use unique endpoints and prioritize source proofs.

| Repository | ABI endpoints | Source proofs | Conditional checks | Prior model claims linked | Typed call checks |
|---|---:|---:|---:|---:|---:|
| Blend | 47 | 7 | 40 | 13 | 27 |
| Comet | 33 | 10 | 23 | 7 | 16 |

The last two columns overlap the conditional endpoints. The 43 typed
checks compare successful call observations against a separately curated
local mapping. They do not change the original AI reviews.

The remaining 63 source gaps fall into three groups when a recovered
helper translation takes priority over a wrapper.

| Evidence available | Blend | Comet | Remaining obligation |
|---|---:|---:|---|
| Opaque local helpers | 21 | 0 | Discharge the premises about the called implementations |
| SDK conversion bindings | 11 | 11 | Prove conversion behavior against the actual encoders and decoders |
| Recovered control flow | 8 | 12 | Justify the inserted unreachable successor for diverging SDK calls and any additional interface or codec assumptions |

The comparison includes 16 methods with recovered helper bodies and the
four prior translation failures or shim cases. All 20 stay conditional.
Both runs still return exit 3. No new native source proofs were awarded.
