# x.3 disabled meter conversion

Run from the repository root with a completed [Store replay](../store/README.md)
and an unused output directory. Both commands work offline.

```sh
python3 -B experiments/universal/disabled/check.py --store .srbl/x3-store --out .srbl/x3-disabled
python3 -B experiments/universal/disabled/controls.py .srbl/x3-disabled
```

The runner recompiles the pinned upstream sources and checks their theorem
types. It extracts the production Caller fuel_consumed closure and error
conversion from locked dependencies using Charon. The full MIR digest strips
only destination options. The restricted MIR, translation, selected Lean
declarations, proof sources and eleven theorem types have separate pins.

## Proven result

DisabledMeter.packed proves the output of the selected conversion is
25769804035. DisabledMeter.host proves that the production closure constructs
this error with absent debug info for any debug info type. DisabledMeter.projected
decodes the word using GuestAbi.immediate, yielding WasmVm and InvalidAction
(1, 6). This supplies the previously open StoreProjection premise for all four
Caller operations and the clean, settlement and replenishment defaults.

The projection is local. To reuse it, import Conversion and install
`local instance : srbl_host30.StoreProjection := DisabledMeter.projection`.
The specialized theorems use the same arguments as their CallerFuel counterparts
with the error and conversion hypothesis removed.

## Scope of the trusted specialization

In soroban-env-common 30.0.1 src/error.rs lines 217–276, Rust rechecks the
outer discriminant during cleanup after moving the Store payload. Aeneas cannot
analyze that partially moved enum directly. disabled_lower.py retains the
original outer and inner switches, the Store payload move, the two enum
constructors, the packing call and the exact selected cleanup through Return.
It specializes the second outer switch to Store. This assumes moving the
payload preserves the discriminant. The selected path uses no borrow of the
outer error in between. The unreachable continuations after Return are removed.

Other paths terminate in explicit rejection markers. The selected Lean module
reuses Store's single-constructor error projection and shared FuelError and XDR
enums. DebugInfo is a type parameter. No opaque definitions from unrelated
translation paths enter the checked module. DisabledMeter.excluded confirms
OutOfFuel is outside this projection and gives no production result for it.

The controls change the payload field, switch destination and cleanup in MIR,
then change InvalidAction to InvalidInput in the generated Lean module. The
last mutation must typecheck in isolation and fail the packed-word proof.
This component inherits Store's trusted adapters and extraction assumptions.
The path restriction is reviewed Python code outside Lean. Universal import
correspondence remains open.
