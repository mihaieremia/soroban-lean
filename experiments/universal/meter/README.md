# x.3 budget and fuel components

Run from the root with the pinned Aeneas and Charon tools in
`AENEAS_HOME`, cached Cargo dependencies, and the Lean bridge available.
Choose a fresh output directory.

```sh
python3 -B experiments/universal/meter/check.py --out .srbl/x3-meter
python3 -B experiments/universal/meter/controls.py .srbl/x3-meter
```

This Linux host extraction uses the default features and locked dependencies
of `experiments/wasm/host30`. The library wrapper only imports the dependency.
Charon starts directly from production `BudgetImpl::charge`,
`BudgetImpl::get_wasmi_fuel_remaining`, and the three Wasmi `Fuel` methods.
The runner checks source paths, spans, structured bodies, crate digests, MIR
before and after marking structured bodies as local for emission, Aeneas
outputs, adapters, proof sources and all 15 theorem types. Only the two output
paths in Charon options are excluded from the MIR hash. Output includes
`report.json`, raw MIR, raw and adapted Lean source, logs and compiled modules
under `lean/`. Import `ProofTracker` from that directory in an isolated Lean
process. Unrelated extractions using the same Rust namespaces can conflict.

* `ProofFuel` relates actual Wasmi fuel consumed, reset, and add after reset to
  the counter model. It proves remaining fuel from arbitrary CPU limits, usage
  and tables including zero price and integer division.
* `ProofCharge` gives the full post-state of the extracted budget implementation
  for **no-input** charges, arbitrary iterations and any of the 95 cost indices.
  It covers shadow mode, tracker mismatch, CPU failure before memory, memory
  failure after CPU, and retained tracker writes. Both x.3 charge sites use
  no input. This theorem does not cover charges with an input parameter.
* `ProofBoundary` relates ordinary charging to `Budget.charge` and composes
  the extracted methods in callback order. Settlement failure retains the
  original fuel. Dispatch failure follows a reset. Refill is a separate
  operation on any budget passed to the return path.
* `ProofTracker` proves writes preserve every other tracker slot, that cost
  tables and untouched fields survive, and that both ordinary charges together
  match `Budget.run` on the original schedule for all counters and budgets.

The mutable tracker reference passes through generic `Option::ok_or_else`
and `Result::branch`. The emitted callers expect two inverse writeback functions
missing from the generic signatures. The pinned adapter keeps both forward
calls and supplies the inverses in `writeback.lean.in`. A separate Boolean
annotation resolves an ambiguous comparison. The controls recompile with a
deliberately discarded tracker write and require Lean to reject the theorem.

**Open for callback coverage.** The trust boundary includes Charon, Aeneas,
the inverse writeback interpretation, library scalar/collection semantics,
clipped multiplication and XDR error projections without diagnostics. Direct
access to budget and fuel records presumes successful borrows and enabled
metering. The order and selection of the calls in the composition remain
modeled. The enclosing dispatch, caller/RefCell access, trace hooks, diagnostic
effects, initialization, rollback, and complete trap semantics need independent
correspondence. No complete host import is credited by this runner.
