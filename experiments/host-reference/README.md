# Compare decoded byte operations with the protocol 30 host

Run from the checkout with the Rust dependencies from the [fee host replay](../wasm/host30/README.md)
cached, Python 3.10+ and the pinned Lean toolchain installed.

```bash
work=$(mktemp -d)
export CARGO_TARGET_DIR="$work/target"
python3 experiments/host-reference/check.py --out "$work/first"
python3 experiments/host-reference/check.py --out "$work/second"
cmp "$work/first/report.json" "$work/second/report.json"
python3 experiments/host-reference/test_check.py -v
```

The runner uses the pinned Cargo manifest and lock with a separate binary name.
It builds offline with three Cargo jobs and creates a fresh host for each observation.
The [Rust probe](main.rs) calls the production Env methods of soroban-env-host 30.0.1
using valid input objects. It reads output buffers back in full and checks the
original input object remains unchanged. Unexpected host errors stop the run.

The 275 cases cover bytes_new, bytes_len, bytes_get, bytes_front, bytes_back,
bytes_put, bytes_del, bytes_push, bytes_pop, bytes_insert, bytes_slice and
bytes_append. They include empty buffers, successful updates, out-of-bounds
indices, reversed slices, and values above 255. Error observations compare
both the error type and code under the [explicit Lean mapping](Observe.lean).

Each row of observations.json has a corresponding theorem in Check.lean.
Lean checks those equalities against [Host.Bytes](../../SorobanLean/Host/Bytes.lean)
using kernel reduction and audits the module's axiom dependencies. The runner
writes report.json after all checks pass. The report records operation counts,
error counts and SHA-256 digests of inputs and generated evidence.

The proof concerns decoded results for these concrete observations. It trusts
the Rust probe, host execution and conversion of observations into statements.
It establishes no general Rust refinement, Wasm guest marshalling, object handle
identity, metering or allocation behavior.
