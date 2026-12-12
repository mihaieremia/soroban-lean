# Does the fee proof reject incorrect outputs?

Run from the repository root with the installed wheel and the same toolchain,
Cargo caches and Lake packages as the Linux steps in
[manual qualification](../../.github/workflows/qualify.yml). Use trusted local
sources and a fresh output directory. The scripts compile Rust and Lean.

```bash
set -e
out=$(mktemp -d)/panel
export CARGO_PROFILE_TEST_DEBUG=0 CARGO_BUILD_JOBS=2
python3 -m unittest benchmarks.evals.test_run
python3 benchmarks/evals/run.py --bin "${SRBL_BIN:-srbl}" --out "$out" --jobs 2
bash benchmarks/evals/calibrate.sh "$out"
cat "$out/summary.json"
```

[Measured Linux results](../../docs/verification/status/Arithmetic.json) cover
14 runs against one [toy endpoint](../../examples/fee-split/contract/src/lib.rs).
For every pair of unsigned 32-bit inputs, the endpoint must succeed, charge
`min(amount, requested_fee)` and leave the remainder as net. The runner pins
the independent signature and the reviewed theorem type. It changes only
temporary copies, regenerates the translation for each case and invokes
`srbl verify --require-coverage`. Regeneration keeps a stale translation
from masking a proof failure.

| Input family | Cases | Expected CLI exit | Required result |
| --- | ---: | ---: | --- |
| Original | 1 | 0 | Proof and statement lock pass |
| Original with unfinished proof | 1 | 1 | Open |
| Reverse, drop or repeat outputs | 6 | 1 | Exact rule refuted |
| Zero request, equal inputs, one unit, either maximum, both zero | 6 | 1 | Exact rule refuted |

The original native and Wasm sample tests must run and pass in every case.
All extraction, comparison, build and import stages must pass too. A CLI
proof failure alone leaves a claim open. For each incorrect variant,
[the runner](run.py) supplies a predetermined witness in the order
`[amount, requested_fee, net, charged]`. A separate [Lean proof](Refute.lean.in)
checks the output against the generated function and proves the negation
of the pinned proposition. The runner requires the axiom audit as well.
An unexpected outcome, missing case or setup failure makes the panel exit
nonzero. Inspect each case's `verification/report.json`, `verification/lean-proof.log`
and, where applicable, `refute.log`.

Five witnesses preserve the total. For example, the reversed implementation
returns (5, 37) for (42, 5) where the specification requires (37, 5).
The calibration script rebuilds that same translation and proves both
[universal conservation](SumOnly.lean) and the negation of the exact rule.
This demonstrates why a project needs a requirement for each output's role.

These are seeded regression tests of one extracted source model. The CLI
does not discover the witnesses. The results give no general detection rate,
compiled equivalence guarantee or verdict on a deployed contract.
