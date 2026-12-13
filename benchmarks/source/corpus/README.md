# Matched source arithmetic cases

One Soroban SDK contract exposes eight pure Rust methods. Both tools receive
the same Rust file, locked natural-language requirements and endpoint choices.
The cases cover order caps, reserve floors, bounded addition, subtraction and
multiplication, absolute deviation and two fee rounding policies. The expected
outcomes in [manifest.json](manifest.json) are targets. Only replay evidence
can establish an srbl result.

From the repository root with the [offline toolchain](../../../docs/tutorials/quickstart.md)
and an installed CLI, run

```bash
export SRBL_HOME="$PWD"
out=$(mktemp -d)/matched
python3 benchmarks/source/corpus/test_corpus.py
python3 benchmarks/source/corpus/prepare.py "$out"
srbl verify --auto --workspace "$out/contract" --spec "$out/spec.json" \
  --jobs 4 --require-coverage --out "$out/run" --json > "$out/result.json"
```

Preparation copies the checked-in source and spec files and creates a Cargo
lockfile from [fee.lock](../../../experiments/wasm/fee.lock), changing only the
local package name. It rejects an existing output directory and checks both
specs against the manifest.

The native srbl model assumes an unused environment. The two branch rules for
the cap and floor use text alone. The six other rules supply explicit formula
or operation metadata to srbl. Both tools receive the same written domains,
including overflow bounds and valid rates. This measures a narrow set of
specified source tasks. Results cannot establish general inference quality,
ledger behavior, host equivalence or overall product parity.

The second input follows [Lusterna's spec](https://github.com/Certora/lusterna/blob/35025ba5f00e580cb42335e55ac896d3a58f6d4d/src/spec.rs).
For an offline format check using a trusted local checkout at that revision, run

```bash
bash benchmarks/source/corpus/check-spec.sh ../lusterna
```

This compiles the Lusterna spec and property definitions in a temporary Rust
project using cached dependencies. It parses the file without starting an
agent. An actual comparison still requires a separate Lusterna run against
the same crate with the supplied lusterna.json, a record of tool revisions,
budgets and assumptions, and review of the formalized statements.
