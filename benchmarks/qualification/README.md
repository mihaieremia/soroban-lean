# Hybrid qualification

Use a primed [source checkout](../../docs/tutorials/quickstart.md). These
synthetic projects are frozen independently of the earlier
[14-case development suite](../source/README.md). Their implementations
and reference answers are now public. Treat future tuning against this
corpus as regression work and reserve new inputs for another blind trial.

| Scope | Projects | Requirements | Expected refutations | Eligible tools |
|---|---:|---:|---:|---|
| Matched Rust | 6 | 30 | 9 | Offline, assisted, hybrid and Lusterna |
| Soroban and multi-crate | 6 | 30 | 6 | Offline, assisted and hybrid |

The [fixture manifest](fixtures/manifest.json) pins implementations, Cargo
templates, entrypoints, descriptions and expected outcomes. Preparation
checks its SHA-256 lock. Each solver receives Rust and locked descriptions.
The matched inputs share the same descriptions and method targets. Expected
outcomes, canonical predicates and sample values stay outside the prepared
workspaces.

## Run locally

From the repository root with Python 3.10 or later, start with the controls.
Set `SRBL_BIN` to an installed executable to override the checkout's CLI.

```bash
python3 -m unittest benchmarks/qualification/test_prepare.py benchmarks/qualification/test_score.py
work=$(mktemp -d)
export CARGO_BUILD_JOBS=2 LEAN_NUM_THREADS=2
python3 benchmarks/qualification/run.py --out "$work/offline" --mode offline \
  --workers 2 --jobs 2 --trials 3 --incremental
jq '.summary' "$work/offline/summary.json"
```

Partial coverage is expected. Use `--projects` with space-separated frozen
IDs for a smaller run. Workers run projects concurrently. Each project reuses
its Cargo build cache. Each trial gets a fresh output directory and queue.
The additional incremental trial rechecks the first trial's proof candidates
and is excluded from fresh counts. A changed-source test is separate.

```bash
python3 benchmarks/qualification/incremental.py --out "$work/edit"
```

This last command runs the original two-crate project, applies the pinned
operand-order change, then checks the edited project cleanly and with the
original candidates. It requires fresh verification of the edited method,
reuse of a candidate from the unchanged crate, and agreement between clean
and incremental evidence. It expects a checked negation in every run.

## Compare configurations

The default matrix includes all modes. Without an explicit provider or
external report directory their eligible cases are recorded as missing.
Offline mode never requests a provider. Assisted mode uses the base rules
with agent drafting. Hybrid mode also uses the extended design grammar.
Both agent modes enable independent review and bounded proof repair.

For a reproducible integration check supply recorded JSON lists under
`$responses/<trial>/<project>.json` in request order. Each trial is numbered
from 1. Use separately prepared response sets if the two modes make different
requests. Recorded drafts measure replay behavior only.

```bash
python3 benchmarks/qualification/run.py --mode hybrid --provider recorded \
  --responses "$responses" --out "$work/recorded"
```

For authorized subscription runs, explicitly select `--provider claude`
instead of recorded responses. Use only isolated synthetic fixtures.
`--attempts`, `--max-requests`, `--request-timeout` and `--budget` set attempt,
request and time limits per run. `--provider-max-usd` optionally caps the
subscription usage estimate. Estimated usage is distinct from billing.
`--timeout` caps the entire CLI invocation in seconds. The runner records
elapsed time, arguments, provider usage and outcomes in the archive.
Successful local trials need zero manual edits. Intervention counts and
budgets for externally generated reports are unknown.

To import existing Lusterna runs, prepare separate synthetic projects using
`python3 benchmarks/qualification/prepare.py --out "$work/fixtures"`. Each
matched project includes a `contract` crate and a sibling `lusterna.json`.
Place each completed Cargo project under `$reports/<trial>/<project>/`,
including `src/lib.rs`, `lusterna/lusterna.json`, `lusterna/properties.json`
and `lusterna/report.md`. The reader checks the matched Rust source, property
IDs, descriptions, entrypoints and overview counts. The importer never starts
Lusterna. Imported rows count toward report agreement only. Their proofs,
adaptations, trial independence and costs are unverified.

```bash
python3 benchmarks/qualification/run.py --mode lusterna --reports "$reports" --out "$work/external"
python3 benchmarks/qualification/score.py "$work/offline" --out "$work/recheck.json"
python3 benchmarks/qualification/compare.py "$work/offline" "$work/external" --out "$work/comparison.json"
```

The comparison accepts multiple disjoint mode or project archives. Add the
assisted and hybrid directories to the same invocation when available. It
keeps the entire frozen denominator, including missing archives, and rejects
duplicate trials. It only computes changes in stable solved sets for complete
and consistent offline and live hybrid runs of at least three trials.

## Interpret the evidence

- Each `summary.json` retains one record per project, mode and fresh trial,
  with relative paths to its artifacts. `config.json` records budgets and
  concurrency. The scorer rechecks archived evidence in place. It relies on
  local execution and does not authenticate the producer.
- `drafted` counts proposals. `exact_predicates` counts exact matches against
  frozen operations or the literal multi-crate answer key. A semantically
  equivalent alternative can miss this conservative comparison. Other
  platform cases lack a machine-readable predicate oracle.
- `replayed` counts checked archival proof or negation evidence. A native
  `expected_matches` credit additionally requires reviewed or locked intent,
  exact predicate agreement and the expected outcome. Adapter observations
  remain separate. `stable_credit` requires unchanged checked evidence on at
  least three trials. All open, interrupted and unsupported cases remain in
  the totals. A matching observed verdict alone establishes no equivalence
  between toolchains or deployed programs.
- Exit 0 means every requested observation matched without a recorded
  inconsistency. Exit 1 flags invalid, inconsistent or contradictory evidence.
  Exit 2 reports invalid inputs or execution setup. Exit 3 indicates missing
  or open cases. A small successful subset cannot establish feature parity.

Each comparison summary includes `open_cases`, grouped by the first unmet
check and keyed by requirement ID with its fresh trial numbers. For native
runs the order is missing predicate, missing reference predicate, differing
predicate, unresolved intent, adapter assumptions and outstanding proof.
Multiple checks can fail together. Inspect the corresponding
`<project>/<mode>/<trial>/proofs/hybrid.json` for the underlying evidence.
External open reports stay separate. Missing and invalid trials have their
own totals. These diagnostics do not affect scoring.

See the [three-trial qualification results](RESULTS.md) and [aggregate](results.json).
