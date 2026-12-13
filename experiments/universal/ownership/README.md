# x.3 caller ownership

Use a complete [delivery](../delivery/README.md) input bundle and a new output directory.

```sh
python3 -B experiments/universal/ownership/check.py --bundle .srbl/x3-run --out .srbl/x3-ownership
```

The offline runner invokes the delivery replay from source in a fresh
subdirectory. It recompiles both ownership modules, checks ten statement hashes
and requires Lean to reject a stale caller at release.

## What is checked

[Attached.lean](Attached.lean) instantiates the caller token with the extracted
Wasmi Caller containing the projected Store. For each phase it uses
Runtime.dispatch with the disabled-meter conversion. It proves that the
concrete caller after the phase is the original caller with the scheduled fuel
counter. Replacing that counter with its original value recovers the *entire*
original value. In particular the store index, engine and configuration, host
data and Wasmi instance agree.

[OwnedLoan.lean](OwnedLoan.lean) uses the selection program and the getter
and loan extraction from delivery. If lookup is absent, the loan branch does
not execute a refill. On any path reaching lookup, settlement and dispatch
succeeded in that order. The concrete post-settlement caller travels through
the wrapper to lookup. The release function uses the caller and backward
function returned by the loan. It runs the extracted replenishment method
and feeds the updated caller back even when replenishment reports a Rust
error. The result is the original caller with exactly the final scheduled
fuel. The stale-release control instead sends the borrowed value back.

## Remaining assumptions

Initial fuel and the disabled flag agree with the supplied caller. Trace
steps, diagnostic reports, escalation and charge-error conversion preserve
those two fields. Other state may change. The proof does not identify a
physical memory address from value equality, establish callback registration,
model unwind or prove cleanup after release. It inherits delivery's projected
execution, lifetime and external-field assumptions. The result is conditional
composition with no additional complete import credit.
