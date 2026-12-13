# Score matched Rust source cases

The [corpus](corpus/README.md) contains eight positive arithmetic requirements
over one Soroban contract. The two inputs share the Rust file, endpoints and
locked descriptions. Six srbl rules add structured operations or formulas.
This exercise measures a specific set of source tasks. It does not measure
overall workflow parity, inference quality or host correspondence.

## Reproduce the srbl evidence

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

Omit `--repeat` for one run or for a run with unresolved obligations.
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
  This positive corpus alone cannot estimate a false-positive rate.
- `paired` counts cases with usable observations from both tools. Matching
  verdicts can include two open results. Agreement is independent of whether
  the expected result was reached.
- Exit 0 means the supplied evidence scored without a contradiction,
  invalid credit or failed receipt comparison. Missing or open results may
  remain. Exit 1 flags those consistency failures. Exit 2 indicates invalid
  input or an output path that cannot be created. For a strict local check,
  require full coverage separately.

```bash
jq -e '.summary.srbl | .expected_matches == .total' "$out/score.json"
```
