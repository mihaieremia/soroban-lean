# Replay the protocol 30 cost evaluator proof

Use a primed checkout with the [source toolchain](../../docs/tutorials/quickstart.md)
and the [Rust host dependencies](../wasm/host30/README.md) cached locally.
From the repository root run

```bash
work=$(mktemp -d)
export CARGO_TARGET_DIR="$work/target"
python3 experiments/budget-reference/check.py --out "$work/first"
python3 experiments/budget-reference/check.py --out "$work/second"
cmp "$work/first/report.json" "$work/second/report.json"
python3 experiments/budget-reference/test_check.py "$work/first"
```

Cargo resolves the locked soroban-env-host 30.0.1 package offline. The
checker copies its SHA-256 pinned budget/model.rs unchanged into a small
crate because the production trait is private. Charon follows the wrapper's
call to the actual evaluator. Aeneas translates that code to Lean. The
checker rejects changes to either external template and replaces both
templates before compilation. It checks the elaborated theorem type and
audits the module for nonstandard axioms.

[charge_refines](Cost.lean) quantifies over both u64 cost coefficients,
every iteration count and every optional input. It requires successful
return of exactly the [Lean component cost](../../SorobanLean/Host/Budget.lean),
including rounding and saturation. The bridge models Rust saturating
multiplication as a clipped natural product and uses Unit for the unused
error payload. The proof relies on those definitions and the extraction
toolchain. It leaves cost selection, trace completeness, VM execution and
the host binary outside its scope.
