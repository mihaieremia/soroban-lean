# FuelRefillable transfer and budget access

Run the [meter replay](../README.md) once, then use a fresh output directory.

```sh
python3 -B experiments/universal/meter/flow/check.py --meter .srbl/x3-meter --out .srbl/x3-flow
python3 -B experiments/universal/meter/flow/controls.py .srbl/x3-flow
```

This component extracts the three production `FuelRefillable` defaults, the
host's `AsBudget` implementation, and `Budget::{bulk_charge,charge,get_wasmi_fuel_remaining}`.
It checks that the two raw `BudgetImpl` methods are identical in both Aeneas
translations. It rebuilds the parent from pinned Lean sources, checks all 15
parent theorem hashes, then checks nine additional theorem types.

The runner retains the original MIR and translation. Only extraction metadata
is changed before Aeneas runs. [lower.py](lower.py) selects the definitions,
reuses the parent budget types, and binds pointer and borrow calls to
[Adapters.lean](Adapters.lean). It discards the unused second result pattern
on three `Result::branch` calls because the generic library returns only the
forward value. The three fuel defaults themselves are copied without edits.

* [Access.lean](Access.lean) covers the budget result on successful and
  conflicting borrows. The snapshot supplies the projected borrow state.
* [Transfer.lean](Transfer.lean) proves when the store is clean, what gets
  charged, and the projected results on disabled metering, dirty fuel,
  budget errors, successful reset and successful refill. The store adapter
  uses the previous Wasmi extraction for consumption, reset and add. The
  disabled-meter error is an arbitrary parameter.
* [Aligned.lean](Aligned.lean) relates these outcomes to the two mutable budget
  calls and the prefix and suffix of the previous meter proof. An error in
  the first charge preserves the input counter. The second charge occurs
  after reset. The caller supplies the intervening budget to the suffix.

The controls remove a production body, alter the access pattern, and change a
shared implementation. A final mutation changes the fuel charge to the wrong
cost index and checks that Lean itself rejects the transfer theorem.

## Remaining correspondence

The extracted `Budget` calls use shared references. Aeneas discards the new
`BudgetImpl` returned by the mutable method at that boundary. The alignment
proof witnesses this new state separately. It cannot prove the live `Rc<RefCell>`
holds it. A full callback certificate needs an implementation-level argument
for shared mutation, borrowing and release, and actual store and caller access.
The adapter assumes the host budget pointer, represents borrow failure by the
Context/InternalError XDR pair, and drops diagnostic payloads. VM error
conversion, callback tracing, escalation, rollback and the parent component's
listed assumptions remain open. No import receives coverage credit here.
