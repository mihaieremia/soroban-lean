# x.3 meter errors

Run after the [evaluation replay](../evaluation/README.md), supplying the same
fresh bundle and a new output directory.

```sh
python3 -B experiments/universal/metererror/check.py --bundle .srbl/x3-run --out .srbl/x3-metererror
```

The runner uses locked local dependencies, checks the upstream reports and
pins, and imports the bundle's compiled modules. The fresh parent replay is
part of the trusted input. Two Charon extractions reproduce the budget and
fuel paths. The original and localized MIR digests discard only destination
options. Both Aeneas runs must succeed. The selected constructors, Lean
sources and 14 theorem statements have separate pins. Negative checks change
the mutable-borrow error code and discard the dirty-fuel diagnostic effect.

## Failure domain

[MeterDomain](MeterDomain.lean) exhausts production meter outcomes on the
projected machine. [Pack](Pack.lean) checks the direct conversions and trap
payload recovery. [ChargeError](ChargeError.lean) checks the exact committed
state or the diagnostic state after a failed debit.

| Failure | Kind, code | Host error word | Additional effects |
|---|---|---:|---|
| Mutable budget borrow conflict | Context, InternalError (2, 7) | 30064771587 | None |
| CPU or memory limit | Budget, ExceededLimit (7, 5) | 21474838275 | None |
| Tracker input mismatch | Budget, InternalError (7, 7) | 30064772867 | None |
| Disabled metering | WasmVm, InvalidAction (1, 6) | 25769804035 | None |
| Dirty caller on refill | WasmVm, InternalError (1, 7) | 30064771331 | Diagnostic attempt |

All words are the packed error carried in a host trap. No debug info is
attached on this default build. The first four paths preserve the state
**after** the meter update, including any budget charge that failed. The
last path additionally runs the diagnostic attempt. The extracted call
passes the fixed fuel-cleanliness message with an empty value slice.
The proof permits this case for arbitrary initial machine states and does
not assert that a successful settlement can leave dirty fuel.

## Source and trust boundary

The first extraction starts at Budget::charge, bulk_charge and
get_wasmi_fuel_remaining. It selects the RefCell mutable-borrow error
closure, pair conversion, generic HostError constructor and Val packing
helpers. The second starts at FuelRefillable::add_fuel_to_vm and selects
the dirty arm and Host::err forwarding call. The downstream handler is
a parameter. The checked diagnostic model supplies its schedule. The
disabled case uses the [existing conversion proof](../disabled/README.md).

[Bound](Bound.lean) specializes Evaluation.compose at all three conversion
sites. Two diagnostic hook compatibility obligations replace the free error
conversion simulations. The generic packing formula is justified only on
the five reachable error pairs. This proof assumes the existing meter and
evaluator projections, the extraction and selection code, compatible
diagnostic effects, and other external callback and cleanup simulations.
It does not establish native allocation, unwinding or full import equivalence.
