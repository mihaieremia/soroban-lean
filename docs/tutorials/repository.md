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
