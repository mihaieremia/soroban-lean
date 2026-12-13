# Extract and verify the host budget dimension

Use the pinned Linux x86-64 toolchain, built Aeneas bridge and cached
Cargo dependencies from the [host extraction](../host-extraction/README.md).
From the repository root, run

```sh
work=$(mktemp -d)
python3 experiments/budget-extraction/test_check.py
python3 experiments/budget-extraction/check.py --out "$work/a"
python3 experiments/budget-extraction/check.py --out "$work/b"
cmp "$work/a/report.json" "$work/b/report.json"
```

The cost model trait and budget dimension are private. The runner resolves
the locked `soroban-env-host 30.0.1` dependency offline and compiles unchanged
copies of its `budget/model.rs` and `budget/dimension.rs` in a local wrapper.
The wrapper uses the production XDR types. The build excludes Tracy.
The checker verifies the file hashes in the Rust inventory and checks
method locations, the complete Charon output except destination paths,
all four generated Aeneas files, and twelve elaborated Lean theorem types.

Aeneas infers a proposition for the unannotated `over_limit` local. The
runner verifies its Boolean type in the pinned MIR and adds the explicit
`: Bool` annotation at exactly one binding before compiling Lean. The
unmodified generated file remains in `Funs.original`. External definitions
provide clipped natural multiplication, Option conversion and XDR error
pairs. The latter preserve the two discriminants used in this scope and
omit diagnostic payloads. The proof relies on the extraction toolchain,
these external definitions and Aeneas scalar operations.

[Dimension.lean](Dimension.lean) reuses the [component proof](../budget-reference/Cost.lean).
For every one of the 95 XDR cost variants it proves successful lookup in
the extracted cost array. For arbitrary coefficients, counts and optional
inputs it relates ordinary debits to the Lean dimension update, including
the peak and the post-debit limit result. A separate theorem covers shadow
debits. The remaining and refund theorems use saturating subtraction.

[Composition.lean](Composition.lean) sequences the extracted dimension
calls in the ordinary CPU-first order of `BudgetImpl::charge`. The two
composition theorems relate one step and arbitrary finite lists to
`Budget.charge` and `Budget.run`. They cover input-shape mismatch, CPU
failure before memory charging, memory failure after CPU charging and
successful sequences. They preserve the projected net and peak counts
at the first failure. The tracker entry, mutable borrow and expected input
shape are supplied. The outer orchestration is modeled by hand.

The output contains the compiled modules under `lean/` for further proofs.

This proof covers the selected dimension methods. It does not establish
schedule initialization, tracker bookkeeping, VM dispatch, refunds at the
right execution points or the completeness of a production charge trace.
