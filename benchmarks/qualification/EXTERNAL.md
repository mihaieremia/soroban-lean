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

## Independently check reported refutations

A separate post-hoc check uses the previous audit directory. Run it after
the solver trials finish, keeping the frozen samples and audit artifacts
outside any provider input. From the same checkout and toolchain environment
as above, run

```bash
python3 benchmarks/qualification/audit_negations.py \
  --audit "$work/all" --out "$work/negations"
jq '{refuted, checked, invalid}' "$work/negations/summary.json"
python3 -m unittest benchmarks/qualification/test_audit_negations.py
```

This command processes completed project audits sequentially. It rebuilds
the pinned Lean source files in another fresh project for each trial with
a Refuted verdict. It uses a concrete pair of u32 inputs from the frozen
fixture, independent of the witness the external agent selected.

The generated `Negations.lean` checks the property tag and target function,
reads the original theorem's elaborated type and proves its negation. The
original proof term is never applied. Lean must establish successful
execution on the sample and a contradiction for the actual postcondition,
including any input guards. Kernel reduction decides the closed arithmetic
claim. The dependency list for each negation must contain only standard
Lean axioms. Depending on an unfinished theorem would introduce `sorryAx`
and invalidate the audit.

Each `negations.json` records the inputs, external theorem name, extracted
function, new theorem name and axiom dependencies. `proof.log` includes the
printed theorem and proof. This check currently expects one unfinished,
tagged theorem per refuted property and a two-u32 endpoint with an inhabited
environment. Ambiguity, unsupported shapes, inadmissible inputs and failed
proof attempts receive zero credit for the affected trial. Any invalid
trial or incomplete count yields exit 1.

A successful check establishes that the formal statement fails at the
chosen input under the extracted model. It does not certify external agent
reasoning, policy interpretation or correspondence to a deployed contract.
These results are separate from the original reports and benchmark scores.

### Conditional diagnostic for an opaque environment

In the December qualification run, trial 3 of Orchard declared an opaque
`soroban_sdk.env.Env` with no accessible inhabitant. The unconditional check
failed. In that run's failed rebuild directory, reproduce the narrower
diagnostic below with the same Lean environment. Keep the failed receipt.

```bash
sed -e '/^private def sampleEnv/,/^$/d' \
    -e 's/^theorem negated_4 :/theorem negated_4 (sampleEnv : soroban_sdk.env.Env) :/' \
    -e '/  revert observed/i\  unfold trial_orchard.Orchard.gift at observed' \
    Negations.lean > Conditional.lean
lake env lean Conditional.lean > conditional.log
grep "depends on axioms" conditional.log
```

With any supplied environment, unfolding the extracted function removes
the unused environment argument from the computation. Lean can then decide
the contradiction at the frozen inputs 3 and 2. This proves
`Env → ¬ claim`. The audit still requires `¬ claim`, so the conditional
result gets no unconditional credit.
