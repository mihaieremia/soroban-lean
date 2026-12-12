# Local examples

Build from a complete checkout with Python 3.10+, GNU patch and the [pinned tools](../../cli/compatibility.json). Install the wheel with pip. Set SRBL_HOME to that checkout and AENEAS_HOME to the pinned extraction bundle. Prime Lake and Cargo as in the [baseline setup](../../tests/fixtures/baseline/README.md), also fetching crates for [the historical fee lock](../../experiments/wasm/fee.lock). The wheel includes example inputs and the checkout supplies shared Lean libraries and SDK shims.

From an empty directory run `srbl demo` to list examples or `srbl demo fee --json` to run one. The other names are storage and counters. Each run creates a fresh directory beneath .srbl/runs. Use the returned run directory to resolve the report. An existing --out directory is refused. No inference provider is contacted. Cargo uses cached crates and Git transport is limited to files. This is intended for trusted projects with installed toolchains and cached dependencies. It provides no process or network sandbox.

The fee check runs the source verification and separate Wasm samples. Storage includes modeled effects. Counters combines a handwritten model with observations on two binaries. These examples still require review.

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
