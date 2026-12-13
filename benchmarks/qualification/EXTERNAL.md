# Audit completed Lusterna proof outputs locally

This optional check rebuilds the Lean portion of trusted Lusterna runs. The
qualification scorer imports report observations separately. Running this
check never changes a score or calls an AI provider.

Use the original projects with their primed Lean toolchain and external
Aeneas and LusternaSpec dependencies. Lake and Lean execute project code.
Only run this on trusted local outputs. The expected layout is
`REPORTS/<trial>/<project>/`, with trial numbers 1 through 3 and the six
matched project IDs from the [frozen manifest](fixtures/manifest.json).
Retain Cargo files, Rust sources and the generated `lusterna` directory in
each project. The scored report archive by itself lacks the Lean files.

From the Soroban Lean checkout, set `reports` to that directory. If a
trusted benchmark setup supplied its own `env.sh`, source it first. Write
to a fresh directory outside the reports tree.

```bash
work=$(mktemp -d)
python3 benchmarks/qualification/audit_external.py \
  --reports "$reports" --project arena --trial 1 --out "$work/single"
python3 benchmarks/qualification/audit_external.py \
  --reports "$reports" --jobs 2 --out "$work/all"
jq '{reported, audited_proven, invalid}' "$work/all/summary.json"
python3 -m unittest benchmarks/qualification/test_audit_external.py
```

Omitting both selectors attempts 18 project runs and retains all 90
observations, including missing outputs. Repeat either selector to choose
a subset. Each trial has a new Lake project with the original configuration
and only the Lean sources of the extracted model and specifications. The
tool checks the original input digests again after replay. Shared dependency
caches can be used by Lake.

Each `<trial>/<project>/audit.json` records the report verdicts, input hashes,
Cargo file differences, tagged target functions and axiom lists. The checker
compares Rust source, locked properties and entrypoints to the prepared
fixtures. It inspects the rebuilt theorem attributes with LusternaSpec,
checks the function each positive theorem invokes and runs `#print axioms`
for every theorem submitted as Proven, including auxiliary lemmas. Only
`propext`, `Quot.sound` and `Classical.choice` are permitted dependencies.
The report's positive counts must match the corresponding checked theorems.

Only an exact Proven verdict can yield an audited positive property.
Refuted, open, conditional and unknown statuses stay visible without
positive proof credit. An unfinished proof of a reported false requirement
can issue a Lean warning. A dependency on `sorryAx` for a positive submission
invalidates the entire trial. A missing input, changed source, malformed
report or failed rebuild also invalidates the trial. Exit 1 indicates at
least one invalid trial. Exit 0 means every requested audit completed and
can include unresolved properties.

The result checks the supplied Lean proofs. It leaves correspondence to
the Rust implementation, fidelity to the natural-language specification,
the necessity of hypotheses and the validity of reported counterexamples
open. Inspect `cargo_changes` for upstream build adaptations before drawing
comparisons. The audit never re-extracts Rust or asserts that the toolchains
used identical dependencies.
