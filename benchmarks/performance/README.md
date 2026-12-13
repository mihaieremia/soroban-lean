# Offline verification performance

This benchmark measures the time a user waits for a complete offline source
run, including Cargo, Charon, Aeneas, review, Lean and independent replay.
It uses the eight locked requirements in the [market fixture](../source/corpus).
It never contacts an AI provider.

## Reproduce

Use the same [primed checkout](../../docs/tutorials/quickstart.md) for both
executables. The optional baseline must have the same evidence format and
support `srbl run --mode offline`. Run from the repository root.

```bash
export CARGO_BUILD_JOBS=3 LEAN_NUM_THREADS=2
python3 benchmarks/performance/source.py --out .srbl/timing-new --trials 3
python3 benchmarks/performance/source.py --baseline /path/to/old/bin/srbl \
  --candidate /path/to/new/bin/srbl --out .srbl/timing-pair --trials 3
python3 -m unittest benchmarks/performance/test_source.py
```

The runner creates a new fixture with its own Cargo target, runs a single
untimed-for-comparison priming pass, then alternates the order of the two
executables across paired trials. Every invocation uses a fresh evidence
directory. Each JSON record includes elapsed seconds, child CPU seconds,
the actual worker limit and a fingerprint of the CLI's replay comparison.
The summary uses warm medians. CPU time measures work across cores and can
exceed elapsed time. The raw priming duration includes a fresh Cargo target
with already installed dependencies. It cannot establish a cold speedup on
its own.

The runner rejects missing or duplicated requirements, skipped replay,
non-source results, changed proof evidence and any provider use. The
comparison includes the input pins, assumptions, predicates, theorem types,
proof hashes and verdicts. Keep both report directories to diagnose changes.
Use the same hardware and toolchain with other loads stopped when comparing
releases. The timings are observations, not CI pass thresholds.

## Scheduling and verification guarantees

- For independent offline source jobs the CLI chooses the smallest of eight
  workers, one per two available CPUs and one per 6 GiB available memory,
  with a floor of one. Linux affinity and visible cgroup v2 quotas and
  ancestor limits apply. Missing resource information falls back to one.
  This is a scheduling heuristic, not a hard memory limit.
- Set `--jobs 1` for serial operation. An explicit `--jobs` overrides the
  heuristic. Provider-backed workflows and runs with a shared strategy index
  retain a serial default. Resuming a session preserves its saved setting.
- The initial signature's Lake setup builds the imported generated modules
  and records the import graph in the same step. A separate fresh project
  still rebuilds and checks each successful source proof or refutation.
- Within one project the verifier asks Lake for toolchain and library paths
  once. A missing or malformed response uses the regular Lake launcher.
  Every statement, challenge, tactic attempt and replay runs in a new Lean
  process. No imported model, checked proof or verdict is shared across jobs.

## Measurements on 13 December 2026

Baseline `31de058`, x86-64 Linux, 24 CPUs in the process affinity mask,
about 126 GiB physical RAM, Python 3.12, Lean 4.36.0-rc2, three Cargo
jobs and two Lean threads. The source fixture was unchanged. All measured
market runs had the same replay comparison SHA-256,
`72166c507b05b835f064623b56356d3ecbacf57219a57aace8d3f9058def5f88`.
The development machine also ran validation jobs, so treat differences
between small samples as approximate.

| Installed CLI, eight requirements | Workers | Elapsed (s) | Child CPU (s) |
|---|---:|---:|---:|
| Original, fresh Cargo target | 1 | 372.73 | 490.35 |
| Final, fresh Cargo target in separate run | 8 | 118.66 | 489.39 |
| Original, warm paired trial | 1 | 290.52 | 322.47 |
| Optimized, warm paired trial | 8 | 44.05 | 327.03 |
| Final, warm trial 1 | 8 | 43.87 | 330.27 |
| Final, warm trial 2 | 8 | 43.08 | 316.48 |

The paired warm trial reduced elapsed time by **84.84%** while using 1.4%
more child CPU time. The final wheel also includes the subsequent changes
to repair and witness checks. Its two warm trials had a median of 43.47 s.
The two fresh-target observations were 68.2% apart. Cargo registry and
machine caches were already populated. These results do not predict a
similar reduction on single-core systems, individual theorems, live AI
requests or all contracts.

### Incremental profiling

Python cProfile and subprocess timings put nearly all elapsed time in
external commands. On the first fresh-target run, Stellar build took
18.6 s and the initial scan finished around 65 s. The original warm
single-worker run performed 16 explicit Lake builds for eight requirements.
These development runs used the checkout CLI on the same warmed workspace.
Each row adds one change to the preceding row.

| Change | Warm run 1 (s) | Warm run 2 (s) |
|---|---:|---:|
| Original single worker | 267.26 | 267.76 |
| Four independent workers | 74.82 | 77.75 |
| Reuse Lake paths within a job | 67.96 | 73.84 |
| Build through signature setup | 63.64 | 78.33 |
| Raise resource-dependent ceiling to eight | 37.28 | 44.26 |

Path reuse removed 24 of 32 `lake env lean` launches, at the cost of eight
path lookups. The signature change removed eight explicit Lake invocations
while preserving all eight independent replay builds. Its wall-time effect
varied between runs. Repeated launches of the same tools dominate remaining
work. Independent replay deliberately does its own build and check.

### Other checks

- Three repetitions of a reviewed natural-number proof took a median of
  3.16 s before path reuse and 2.77 s after. Adding an Aeneas import gave
  8.22 s before and 5.89 s after. Each run checked the statement, proof
  and replay in separate processes.
- The [square witness](../../docs/tutorials/proof_repair.md) on the market
  contract took 59.85 s before propagating the resolved paths through the
  retry loop and 56.50 s after. Seven more Lake launches were avoided.
  The replay comparison fingerprint was identical.
- A mixed control kept the first four market requirements and changed the
  first description to `Return the larger input.` It retained one checked
  refutation, three proofs and four uncovered endpoints. Provider-free
  replay reproduced exit 1 in 134.78 s on the original default and 44.31 s
  on the final default. The initial four-worker check took 38.69 s and
  43.63 s respectively during concurrent development runs.

### Fixed-worker follow-up

After the other runs finished, the installed wheels ran the same mixed
control at four workers in original, final, final, original order. The
original took 37.581 and 37.654 s and the final took 34.340 and 33.380 s.
Median elapsed time fell from 37.62 to 33.86 s and median child CPU time
fell from 149.17 to 134.22 s. Both reductions are about 10%. The four
replay comparison fingerprints agreed. To reproduce this control, use
the warmed fixture from a benchmark run and a fresh output directory per
invocation.

```bash
jq '.properties = .properties[:4] | .properties[0].description = "Return the larger input."' \
  .srbl/timing-pair/market/spec.json > .srbl/timing-pair/mixed.json
for variant in original final final original; do
  out=$(mktemp -d)
  time "/path/to/$variant/bin/srbl" run --mode offline --jobs 4 \
    --workspace .srbl/timing-pair/market/contract --spec .srbl/timing-pair/mixed.json \
    --out "$out/run" --json > "$out/report.json" || test "$?" -eq 1
  jq -e '.exit_code == 1 and [.obligations[].status] ==
    ["refuted","proved","proved","proved","open","open","open","open"]' "$out/report.json"
done
```

The full installed suite on the final wheel passed 651 tests with one
optional live-provider test skipped. The portable subset passed all 640.
Run the benchmark acceptance controls with
`python3 -m unittest benchmarks/performance/test_source.py`.
