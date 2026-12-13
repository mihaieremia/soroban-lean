# Compare decoded u32 vectors with the protocol 30 host

Use Python 3.10+, the repository's pinned Lean toolchain and the local Rust
dependency cache from the [fee host replay](../wasm/host30/README.md).
From the checkout run the following commands.

```bash
work=$(mktemp -d)
export CARGO_TARGET_DIR="$work/target"
python3 experiments/vec-reference/check.py --out "$work/first"
python3 experiments/vec-reference/check.py --out "$work/second"
cmp "$work/first/report.json" "$work/second/report.json"
python3 experiments/vec-reference/test_check.py -v
```

The [probe](main.rs) invokes soroban-env-host 30.0.1 with valid VecObject
handles and U32 elements. It unpacks returned vectors, checks original input
vectors remain unchanged and records both type and code for expected host
errors. Each case uses a fresh host. A missing search index is encoded as
JSON null. The complete u64 from binary search retains the found bit.

The generated Check.lean contains a theorem for every row of observations.json.
The 430 cases compare 14 [vector operations](../../SorobanLean/Host/VectorModel.lean)
and three [search operations](../../SorobanLean/Host/CollectionAbi.lean) against
the [observation mapping](Observe.lean). They include empty vectors, duplicates,
u32 limits, insertion at the end, out-of-bounds indices and reversed slices.
Binary search uses sorted inputs. The checker uses kernel reduction and audits
axiom dependencies. It writes report.json only after the Lean checks pass.

This establishes finite agreement for the decoded observations. It relies on
the Rust host execution, probe and statement generator. It does not cover other
element types, the two guest linear-memory vector imports, metering, resource
exhaustion, guest handles or universal equivalence to the Rust implementation.
