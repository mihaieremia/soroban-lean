# Hybrid qualification on 13 December 2026

This developmental run measured 12 synthetic projects with 60 requirements,
including 15 deliberately false ones. Each configuration ran three times
on fresh outputs. Each row represents 30 requirements and 90 observations.
The [manifest](fixtures/manifest.json) has SHA-256
`a9605507ace27416b075a7dceb88de42e142c04d2fa24ca79db5703475b260f1`.
The corpus is now public. Further improvements on these inputs measure
regression performance.

## Shared Rust cases

| Mode | Positive | Refuted | Open | Expected outcomes | Stable native cases |
|---|---:|---:|---:|---:|---:|
| Offline | 30 | 15 | 45 | 45/90 | 15/30 |
| Assisted | 47 | 15 | 28 | 62/90 | 20/30 |
| Hybrid | 56 | 18 | 16 | 74/90 | 23/30 |
| Lusterna reports | 63 | 27 | 0 | 90/90 | See independent checks below |

Native credit requires exact reference predicate agreement, accepted intent
and replayed source evidence. Offline, assisted and hybrid drafted 48, 69 and
83 predicates respectively. Of those, 48, 66 and 80 matched the reference
and 45, 66 and 80 had replay evidence. These checks are independent.
A proof of a differently expressed rule can receive zero qualification credit.

Hybrid had nine stable cases outside the offline set. It lost stable credit
for `dispatch-label` because intent was unresolved twice. Evidence also varied
for `dispatch-divide` and `kiln-balance`. The no-loss and repeatability gates
therefore failed. Assisted varied on `dispatch-label`. No parity claim follows.

The 16 open hybrid observations comprise seven missing predicates, three
unresolved reviews, three outstanding proofs for `dispatch-extra` and three
replayed refutations for `signal-alarm` with a different predicate. These
are priorities for further work on conditional arithmetic, witness search
and review consistency. Keep the predicate comparison strict unless an
equivalence proof justifies a different expression.

## External evidence

The Lusterna runner used revision
`35025ba5f00e580cb42335e55ac896d3a58f6d4d`. The importer verified the Rust
source and specification labels. All 18 projects changed Cargo.toml and
Cargo.lock during setup. A local wrapper resolved the Aeneas release tag
to its pinned commit. The two toolchains have different build environments.

The separate [Lean audit](EXTERNAL.md) rebuilt all 63 positive proofs and
proved 26 of the 27 negations unconditionally with standard Lean axioms.
Trial 3 of `orchard-gift` requires an inhabitant of an opaque environment.
A diagnostic proof succeeded given that assumption. It gets no unconditional
credit. The external reports lack a native exact predicate check. The audit
checks elaborated statements and targets, leaving natural-language fidelity
and extraction correctness open. External compute budgets and intervention
counts are unavailable.

## Soroban and multi-crate cases

| Mode | Positive | Refuted | Open | Expected outcomes | Stable native cases |
|---|---:|---:|---:|---:|---:|
| Offline | 12 | 3 | 75 | 15/90 | 5/30 |
| Assisted | 8 | 3 | 79 | 11/90 | 2/30 |
| Hybrid | 9 | 3 | 78 | 12/90 | 3/30 |

Only the five multi-crate cases have reference predicates in this group.
All modes replayed those 15 observations. Unresolved intent cost hybrid
three credits and assisted four. The other 25 cases have expected verdicts
but lack a machine-checkable predicate oracle. Hybrid supplied no predicate
on 67 of those 75 observations and drafted eight. All 75 remain open.
Both runs of the separate finite Wasm checks agreed on the 60 samples
across 13 compiled contracts. Samples receive zero formal proof credit.

## Reproduction and limits

Use the [runner and comparison](README.md) with three trials, two jobs,
four offline workers with incremental checks, and three workers for the
combined assisted and hybrid queue. The live settings were two attempts,
20 requests, 120 seconds per request and 600 provider seconds per project
trial. Only the isolated synthetic inputs used the Claude Code subscription.
There were no manual proof edits in native trials.

| Mode | Summed trial seconds | Requests | Estimated usage in USD |
|---|---:|---:|---:|
| Offline | 4326 | 0 | 0 |
| Assisted | 3814 | 361 | 3.06 |
| Hybrid | 5747 | 320 | 3.55 |

Times include parallel work and warmed Cargo caches. Usage is an estimate,
not a bill. The [aggregate](results.json) retains trial references for open
cases and archive digests. No native observations were missing, invalid
or contradictory. Comparison returned 1 for varying evidence. All 12
offline incremental comparisons agreed. A separate two-crate edit rechecked
the changed method and reused an unaffected candidate with clean-run agreement.

The original qualification overlapped development of the CLI, including
changes to dependency fingerprints. The synthetic sources and descriptions
were frozen. The CLI revision was not fixed across trials. These results are
development measurements. The subsequent repository workflow, redrafting,
protocol inference and strategy index were developed in an isolated checkout
and are excluded. Future comparisons need a fixed binary and fresh unseen cases.
