# Local examples

Follow the [quickstart](../tutorials/quickstart.md) for installation and fee
dependencies. For storage and counters also prepare the Cargo locks and caches
shown in the [qualification workflow](../../.github/workflows/qualify.yml).

| Command | Scope |
| --- | --- |
| `srbl demo fee --json` | Exact extracted fee rule with separate Wasm samples |
| `srbl demo storage --json` | Typed persistent limit, initialization and preservation under modeled host calls |
| `srbl demo counters --json` | A handwritten model and two sampled Wasm binaries |

Set `SRBL_HOME` to a primed checkout. Run `srbl demo` to list the choices.
Each demo uses a new directory beneath `.srbl/runs` unless you provide
`--out`. Existing directories are refused. Resolve the report path relative
to the returned `run` directory. Each result still needs review.

Demos use cached Cargo dependencies and restrict Git transport to local
files. They execute build tools and project code. Use a separate sandbox
if you require network isolation.

## Time to first result

On a shared Linux x86_64 host, creating a Python environment and installing the
local wheel took 2.65 seconds. [Five pairs](status/DemoTimings.json) produced
ten byte-identical verification reports, including the exact fee statement lock.
All dependencies were already available. Other qualification jobs ran concurrently.

| Run | Median elapsed | p95 elapsed | Median Lean proof | p95 Lean proof | Peak process RSS |
| --- | ---: | ---: | ---: | ---: | ---: |
| `srbl demo fee --json` in an empty directory | 62.498 s | 64.017 s | 3.070 s | 3.354 s | 2,763,060 KiB |
| `srbl verify` in the same project with a new output directory | 7.921 s | 8.178 s | 2.991 s | 3.282 s | 2,760,740 KiB |

Reproduce from the checkout after priming the dependencies above. Supply one
wheel. Each pair uses a new project directory containing a space.

```bash
export CARGO_BUILD_JOBS=6 CARGO_PROFILE_TEST_DEBUG=0 LEAN_NUM_THREADS=6
python3 scripts/compat/demo_timings.py /path/to/srbl-0.2.0rc1-py3-none-any.whl \
  --pairs 5 --out "$(mktemp -d)/measure"
```

The demo's repeat command creates another fresh project. To reuse compiled
dependencies, point `srbl verify --manifest` at `fee/exact-fee.json` beneath
the demo's returned run directory and pass `--require-coverage --out` with
a new directory. The proof interval runs from the Lean proof stage to the
statement lock check. Linux `wait4` reports the largest process RSS in the
child tree. Concurrent processes can use more memory in aggregate. With
five pairs the nearest-rank p95 is the slowest sample. These automated
measurements exclude initial tool downloads and human onboarding.
