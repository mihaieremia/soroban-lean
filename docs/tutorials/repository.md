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
subscription limits. Live use is restricted to approved isolated synthetic
fixtures and the existing Claude Code subscription. This command defaults to
two attempts, 20 requests, 120 seconds per request and 600 total provider
seconds. Local compilation and proof checking have separate time limits.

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
