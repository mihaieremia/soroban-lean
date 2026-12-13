# x.3 caller and store fuel access

Use a fresh output directory and a completed [flow replay](../meter/flow/README.md).
The runner recompiles the pinned upstream sources and checks all 24 upstream
theorem types. It accepts no compiled modules from the supplied directory.

```sh
python3 -B experiments/universal/store/check.py --flow .srbl/x3-flow --out .srbl/x3-store
python3 -B experiments/universal/store/controls.py .srbl/x3-store
```

The two Charon runs use the locked default Linux host dependency. The first
starts at four public Caller methods in soroban-wasmi 29.0.0. The second
starts at the actual FuelRefillable implementation for Caller in
soroban-env-host 30.0.1. The checks include the four host macro invocations
and their error conversion closures. Only Charon's destination options are
removed before hashing MIR. Marking structured dependency declarations local
for Aeneas emission changes no function body. Both translations must succeed.

[lower.py](lower.py) reuses ten definitions identical to the existing meter
translation, including Fuel and its operations. All Caller declarations
must match the second extraction. The selected four macro methods and their
twelve closure declarations are copied verbatim. Lean then checks the
following statements and audits their axioms.

* [Caller.lean](Caller.lean) connects the engine config flag to the Wasmi
  metering guard and proves the exact read, reset and add outcomes for any
  Caller payload and any counter values. Mutations specify the entire
  returned Caller and borrow writeback function. On disabled metering the
  store remains unchanged. Addition delegates to the original Fuel.add_fuel
  for arbitrary deltas, preserving its failure semantics.
* [Alignment.lean](Alignment.lean) relates all four extracted host wrappers
  to ProductionFlow.store. Its disabled parameter is computed from the
  caller's actual configuration flag. The error conversion premise applies
  only when that flag is false. No assumption of available fuel, zero
  counters or successful addition is needed.

[controls.py](controls.py) rejects an opaque store method, changed macro
origin, modified shared Fuel source and inconsistent Caller extractions.
It recompiles a mutation using the remaining field where the total field
is required and checks that Lean rejects CallerFuel.total.

## Scope of the component proof

[StoreAdapters.lean](StoreAdapters.lean) represents unread payloads by
arbitrary bitstreams and the read-only engine Arc by its value and opaque
metadata. It models the standard Result::ok operation. Rust aliasing,
ownership lowering, Arc pointer validity and scalar semantics are trusted.
The full frame equality concerns those representations.
[Projection.lean](Projection.lean) retains only the Store constructor used
by the four closures. Wasmi-to-host error conversion is a parameter.
The result does not establish concrete diagnostics, host budget persistence,
VM dispatch or transaction rollback, and grants no complete import credit.

[Defaults.lean](Defaults.lean) installs the four extracted methods on
Caller and proves the default clean check, settlement and refill agree with
the projected fuel implementation. The equality retains the entire updated
Caller, including fields outside the fuel counter. The loan restoration
function is handled separately by the caller proof.
