# Typed allocation correspondence for x.3

Run from the repository root with a previous combined bundle as a source of pinned Lean files.

```sh
python3 -B experiments/universal/representation/check.py \
  --bundle .srbl/universal/combined-v3 --out .srbl/universal/new-representation
```

The output path must be fresh. This re-extracts the production callback with
Charon in offline mode, normalizes only the LLBC destination options, rebuilds
delivery and its generated dependencies from source, checks Lean statement
hashes and standard axioms, and runs three negative controls. Upstream
extraction and negative controls for each input component still require their
own replays. The report remains conditional.

* `paths.py` traces local copies, reborrows, field indices and selected calls.
  It checks the host handle in settlement, charge, body and refill, the
  ledger borrow and the three exclusive budget borrows. Each enumerated
  return path must contain one clone and one drop in order. The 127 paths
  count syntactic branches including continuations, without a feasibility
  claim. The audit is a trusted projection over a pinned graph. It does
  not execute arbitrary MIR, prove memory safety or cover unwind paths.
* `Machine.lean` projects a typed caller through the host allocation into
  the ledger cell and budget heap, preserving alias visibility on writeback.
  The caller supplied to the extracted metering operation retains the
  original store fields with its data replaced by the resolved budget.
* `Binding.lean` proves agreement on return or trap and final projected
  fields. Ledger errors can modify the budget heap and remaining host data.
  They preserve ledger, allocation identity, configuration and fuel.
  Trace, conversion, escalation and cleanup must commute with projection.
* `Identity.lean` separately requires these external stages to preserve
  allocation identities and the two live strong counts. Under these
  assumptions, even an early trap preserves those observations.
* `Lifetime.lean` brackets a simulation with the modeled 64-bit Rc
  operations. The initial strong count must be live and below saturation.
  The final drop operates on the captured allocation. External operations
  must return temporary references before this drop. Raw pointer validity,
  allocator behavior, aliasing rules, provenance and the relationship
  between native memory and the typed heaps remain trusted.

This is component evidence only. No complete production import is counted.
