# Score matched Rust source cases

The [market suite](corpus/README.md) contains eight positive arithmetic
requirements. The [ticket suite](additional/manifest.json) adds five expected
proofs and one expected refutation. Each pair of inputs shares the Rust file,
endpoints and locked descriptions. Six market rules and all ticket rules add
structured operations, formulas or Lean propositions to the srbl input. The exercise measures
these 14 source cases. It does not establish overall workflow parity,
inference quality or host correspondence.

## Run both suites offline

From a primed checkout use a fresh output directory. Both the verifier and
the scorer run locally. Set `SRBL_BIN` to an installed executable for a wheel
test. The default uses the current checkout's `cli/srbl.py`.

```bash
out=$(mktemp -d)/suites
CARGO_BUILD_JOBS=4 LEAN_NUM_THREADS=2 python3 benchmarks/source/run.py \
  --out "$out" --parallel --jobs 4 --repetitions 2
jq '.summary, (.suites[] | {name, evidence_match, diagnostics})' "$out/summary.json"
python3 -m unittest benchmarks/source/test_runner.py benchmarks/source/test_score.py
```

The runner prepares each contract once with pinned dependencies, then
rebuilds proofs in fresh directories. Repetitions share the local Cargo
cache. Use `--suite corpus` or `--suite additional` for one suite.
`--parallel` allows the suites to run concurrently, each with its own
`--jobs` limit. `--timeout` limits each invocation in seconds.
`--reports DIR` optionally reads existing Lusterna results from
`DIR/corpus` and `DIR/additional` as described below.

The aggregate keeps each unique case separate from repeated observations.
A failed invocation retains all expected cases with missing evidence. Each
successful scoring pass records the observed exit code, elapsed seconds,
tool versions, source digests, assumptions and archived evidence. The
`reproducible` count covers case-level outcomes and proof evidence that
matched on every repetition. The stricter suite-level `evidence_match`
also compares the complete verifier evidence, excluding its directory,
status, exit code and optional receipt. The runner separately checks the
expected exit code on each attempt. A single run leaves repeat metrics null.

The ticket suite expects verifier exit 1 and a Lean-checked negation.
It cannot issue a success receipt. Its evidence digest enables repeat
comparisons without turning a refutation into a success receipt. Runner
exit 0 requires the expected verdict for every srbl case, consistent
evidence and the correct exit codes. The Lusterna columns describe imported
observations only. Inspect diagnostics for unavailable external reports.
No independent Lusterna run is required for a local regression pass.

## Inspect one suite in detail

With the [primed toolchain](../../docs/tutorials/quickstart.md) and installed
wheel, run these commands from the repository root. The scorer itself only
reads local artifacts. It never starts either tool or contacts an agent.

```bash
export SRBL_HOME="$PWD"
out=$(mktemp -d)/matched
python3 benchmarks/source/corpus/prepare.py "$out"
for run in first repeat; do
  srbl verify --auto --workspace "$out/contract" --spec "$out/spec.json" \
    --jobs 4 --require-coverage --out "$out/$run" --json > "$out/$run.json" || break
done
python3 benchmarks/source/score.py --corpus "$out/manifest.json" \
  --srbl "$out/first/source.json" --repeat "$out/repeat/source.json" \
  --out "$out/score.json"
jq '.summary, .comparison' "$out/score.json"
python3 -m unittest benchmarks/source/test_score.py
```

Omit `--repeat` for one run. For the ticket suite, supply
`--corpus benchmarks/source/additional/manifest.json` and the archived files
under `additional/1/proofs/source.json` and `additional/2/proofs/source.json`
from the runner's output.
Use the archived `source.json` next to the proof directories. The scorer
checks the source, specification and successful receipt digests. It compares
the replayed proof file, generated model for proven cases and elaborated
theorem type in the replay log with the verifier's evidence. It does not
rerun Lean. Keep the original artifacts in a trusted location. Hash checks
detect changes relative to the recorded evidence and cannot authenticate
its producer. A matching receipt indicates equal recorded inputs and results
across the supplied runs. Independent execution still requires running each
command separately.

## Import an existing Lusterna report

Pass `--lusterna /path/to/contract` to the same scorer invocation with a
fresh output name. Supply a separate checkout with the matched Rust source
at `src/lib.rs` and Lusterna's generated `lusterna/lusterna.json`,
`lusterna/properties.json` and `lusterna/report.md`. The reader uses the
[pinned overview format](https://github.com/Certora/lusterna/blob/35025ba5f00e580cb42335e55ac896d3a58f6d4d/src/stage/report/templates/overview.md).
It checks the source digest, locked properties, IDs, titles and theorem
counts. Changed Rust sources require separate assessment. Preserve the tool
revisions, budgets, adaptations, Lean artifacts and assumptions alongside
the report. Review the formal statements before drawing comparisons.

Lusterna rows are **report only**. The scorer has no independent replay of
their Lean proofs. A conditional proof stays conditional. A synthetic report
in the test suite only exercises the parser. Without a real run there are
zero paired cases and the missing tool's match fraction is null.

## Interpret the score

- The denominator includes every manifest case. Summaries also break down
  the results by category. Missing rows, skipped tasks and tasks marked
  `Not run` stay outside the executed count.
- An exact expected match uses the manifest verdict. Conditional results
  receive no unconditional credit. A reported proof against an expected
  refutation, or the reverse, appears under `contradictions`. A claimed srbl
  proof or refutation without the required replay appears in `invalid_credits`.
  One refutation case alone cannot estimate a false-positive rate.
- `paired` counts cases with usable observations from both tools. Matching
  verdicts can include two open results. Agreement is independent of whether
  the expected result was reached.
- Exit 0 means the supplied evidence scored without a contradiction,
  invalid credit or failed evidence comparison. Missing or open results may
  remain. Exit 1 flags those consistency failures. Exit 2 indicates invalid
  input or an output path that cannot be created. For a strict local check,
  require full coverage separately.

```bash
jq -e '.summary.srbl | .expected_matches == .total' "$out/score.json"
```

## Matched run on 2026-12-13

| Synthetic suite | srbl structured | srbl from prose | Lusterna report |
|---|---|---|---|
| Market | 8 proofs | 8 proofs | 8 proofs |
| Ticket | 5 proofs, 1 refutation | 5 proofs, 1 refutation | 5 proofs, 1 refutation |

Both structured runs matched all 14 expected outcomes with identical replay
evidence. The separate installed-wheel run used only method names and
the shared descriptions to generate its obligations. The grammar was
developed with these examples in view. This is a regression test with
known inputs. It cannot measure generalization to unseen prose.

The comparison used Lusterna at revision
`35025ba5f00e580cb42335e55ac896d3a58f6d4d` with its pinned dependencies,
Claude Code via subscription and isolated synthetic projects. The setup
resolved the Aeneas nightly version tag to the commit expected by Lusterna
and built LusternaSpec before resuming formalization. Both runs completed
translation, formalization, proof and report generation. The scorer matched
all 14 verdicts. The SHA-256 digests of the local reports were

- Market `359ef0a0c5efcbf0050411f6c726dcad8c3c4f1c911afb118b4c222d37ccc69b`
- Ticket `660f760a35c028ea9ec93d0a219c1c0efebcdb7b54532146b7c900fcbc551c8f`

A separate local rebuild of the two Lusterna outputs checked the axiom
dependencies of all 13 positive theorems. Only standard Lean axioms were
used. Lusterna reported the false rule as refuted and left its positive
theorem with `sorry`. The [separate negation](additional/Refutation.lean)
imports only the generated extraction and checks the reported witness
with Lean. The minimum of 5 and 3 is 3, while the property demands 5.
The srbl refutation independently uses 2 and 1.

These are arithmetic and control-flow examples. Neither the verdicts nor
the axiom checks establish equivalence of the two formalizations, deployed
Wasm behavior, stateful SDK coverage or overall product parity.

### Repeat the prose check

Use the prepared directories from the offline runner above and a primed
installed wheel. This command supplies a design document to the verifier
and reads the expected outcomes after verification.

```bash
export SRBL_HOME="$PWD"
for suite in corpus additional; do
  python3 benchmarks/source/prose.py "$out/$suite" --out "$out/prose-$suite"
done
```

### Rebuild trusted Lusterna output

After scoring, set `reports` to the parent of the two original projects.
Use the Lusterna toolchain environment and its primed dependencies.
This optional step runs Lake and Lean on local project code. Only use
trusted fixtures. It does not invoke a provider. The parser expects the
single-namespace, tagged theorem format of the recorded runs.

```bash
for suite in corpus additional; do
  python3 benchmarks/source/replay_external.py "$suite" "$reports/$suite" \
    --out "$out/audit-$suite"
done
```

Inspect the theorem names and axiom lists in each `audit.json`. This check
rebuilds the supplied Lean extraction and specifications. It leaves the
Rust translation and correspondence between text and propositions as
separate assumptions.
