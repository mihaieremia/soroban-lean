# Frozen synthetic workspaces

The [manifest](manifest.json) records 60 requirement targets across 12
projects, with one requirement per endpoint. Its [digest](manifest.sha256)
covers the descriptions, expected outcomes, package layout, implementation
digests, incremental edit, Cargo template and dependency lock. These are
new fixtures authored for this evaluation. Several descriptions deliberately
exercise previously supported grammar. Once a solver is tuned on a failure,
treat that case as a regression example in later evaluations.

| Cohort | Projects | Endpoints | Expected true | Deliberately false |
|---|---:|---:|---:|---:|
| Matched Rust | 6 | 30 | 21 | 9 |
| Soroban and multi-crate | 6 | 30 | 24 | 6 |

The matched cohort uses only two u32 arguments and an unused SDK environment.
Each case records an independent arithmetic requirement and a valid input
sample. The platform cohort covers vectors, maps, byte strings, instance
and ledger storage, expiration, authorization, nested invocation, rollback
and a two-package workspace. Platform observations have their own denominator.
A truth label is an expected result for scoring. It grants no proof credit.

## Prepare solver inputs

From the checkout root, use a fresh destination.

```bash
work=$(mktemp -d)
python3 benchmarks/qualification/prepare.py --out "$work/inputs"
python3 -m unittest benchmarks/qualification/test_prepare.py
```

Each project directory contains a `contract` workspace with locked SDK
dependencies, `requirements.md` and `spec.json`. Matched projects also
contain `lusterna.json`. The two JSON specifications contain the same
locked descriptions and endpoint names. The preparer keeps labels,
canonical operations, samples and observation code out of the generated
inputs. Use only the prepared contract and intended specification in a
solver trial. Keep the scorer and answer key separate from provider inputs.

## Exercise compiled examples offline

Use the repository's pinned Stellar CLI and Rust toolchain with the
wasm32v1-none target and cached SDK 28 dependencies. Run the following in
the same shell.

```bash
export CARGO_TARGET_DIR="$work/target"
python3 benchmarks/qualification/fixtures/observe.py --out "$work/a"
python3 benchmarks/qualification/fixtures/observe.py --out "$work/b"
cmp "$work/a/observed.json" "$work/b/observed.json"
```

The observation runner builds 13 Wasm files from the locked workspaces,
pins each file in its generated SDK client and tests it in a separate
harness. Matched examples compare actual results with the arithmetic
requirement at the recorded input. For deliberately false claims the
check requires disagreement. The [platform tests](platform.rs) exercise
all 30 platform endpoints. They use default test ledger settings, SDK
mock authorization for admitted calls and ordinary authorization failure
for rejected calls. These finite checks help identify incorrect fixture
labels and do not establish universal properties or deployed host fidelity.
