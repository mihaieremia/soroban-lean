# Local examples

Build from a complete checkout with Python 3.10+, GNU patch and the [pinned tools](../../cli/compatibility.json). Install the wheel with pip. Set SRBL_HOME to that checkout and AENEAS_HOME to the pinned extraction bundle. Prime Lake and Cargo as in the [baseline setup](../../tests/fixtures/baseline/README.md), also fetching crates for [the historical fee lock](../../experiments/wasm/fee.lock). The wheel includes example inputs and the checkout supplies shared Lean libraries and SDK shims.

From an empty directory run `srbl demo` to list examples or `srbl demo fee --json` to run one. The other names are storage and counters. Each run creates a fresh directory beneath .srbl/runs. Use the returned run directory to resolve the report. An existing --out directory is refused. No inference provider is contacted. Cargo uses cached crates and Git transport is limited to files. This is intended for trusted projects with installed toolchains and cached dependencies. It provides no process or network sandbox.

The fee check runs the source verification and separate Wasm samples. Storage includes modeled effects. Counters combines a handwritten model with observations on two binaries. These examples still require review.
