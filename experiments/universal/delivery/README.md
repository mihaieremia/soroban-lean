# Combined getter simulation

The [runner](check.py) reads regenerated source from the schedule, caller,
trap, writeback, store, disabled-meter and selection outputs. It checks every scoped source digest, recompiles
73 modules into a fresh directory, checks eighteen new statement hashes and
requires Lean to reject a change from dispatch charging to Wasm instruction
charging. A second mutation allows shared access for refill and must also fail. Use the [parent runner](../README.md) or replay from its outputs.

```sh
python3 -B experiments/universal/delivery/check.py --bundle .srbl/x3-run --out .srbl/x3-delivery
```

[Installed.compose](Installed.lean) compares the projected result and
post-state of the two schedules, including the resource heap and fuel.
On success it relates the actual word to the ledger **at read time**.
A trace hook can run before that read.

[LiveSchedule](LiveSchedule.lean) requires exclusive access for all budget operations, including the remaining-fuel read. It tracks
debits and updates the pointed-to allocation before error conversion. The
writeback lemmas cover aliases and unrelated allocations. [Delivery](Delivery.lean)
uses the extracted successful caller loan for a supplied token. The transport
lemma preserves the error selected by escalation through typed trap wrapping.
It does not identify that error with the original pending host error.

The starting state is a projection. The concrete pointer and caller token
still need to be established from the registered callback. The schedule
takes trace, diagnostic, escalation, charge error conversion and cleanup
simulations as hypotheses. Concrete pointer correspondence and the dispatch path
inventory remain separate evidence. This proof earns no import credit.

[Runtime.transition](Runtime.lean) connects each phase to the extracted
Caller methods, including the updated counter and heap on error before
conversion. It requires the projected fuel and metering flag to match the
input caller. [Runtime.linked](Linked.lean) supplies the extracted disabled-meter conversion.

[Observed.lookup](Observed.lean) connects the projected branch program to
the scheduled trace gates and meter outcomes. It proves lookup is reached
exactly when the entry sequence and return trace succeed. It uses the
checked success of the U32 validation and marshal phases and the pure
augmentation projection. The loan result concerns the caller token supplied
at read time. Live pointer identity across trace hooks still needs a proof.
