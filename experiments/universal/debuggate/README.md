# x.3 diagnostic gates

Replay with a fresh workspace containing delivery, replay/state, diagnostics,
escalation, tracecells and shadow. Use an unused output path.

```sh
python3 -B experiments/universal/debuggate/check.py \
  --delivery "$bundle/delivery" --out "$bundle/debuggate"
```

The runner validates the pinned LLBC from diagnostics and state, joins the
host field indices to the production HostImpl layout, and checks the branch
conditions, trace writes, guard drops and event borrow ordering. Negative
controls change each field and remove the Lean release increment. Like other
delivery extensions, the runner takes upstream compiled modules from the same
trusted replay.

The module implements Failure.Diagnostic.Ops and Escalation.Hooks. Frame
contains the trace cells, the diagnostic and event counters, diagnostic level,
a stack of saved budget modes, and the remaining state. The stack represents
closure-local variables. The heapShadow and embedded adapters use the shadow
budget projection. The embedded updater must implement replacement of the
selected budget heap while preserving the other payload fields.

The gate acquires a shared diagnostic-level guard through the closure, then
releases it. On the active path it attempts to write true before entering
shadow mode and false after leaving, even when shadow entry fails. The final
write does not restore an incoming true. If the disable cell is busy both
writes are skipped. The event borrow is exclusive until recording returns.
Cleanup covers success, skipped gates, borrow errors and all staged failures.
The compatible theorem reduces Escalation.Compatible to correspondence of
entry, exit, stage work, contract sampling and event insertion.

The Rust-to-Lean projection, RefCell and no-unwind assumptions remain trusted.
Stage work operates on the remaining state and must respect those guard
lifetimes. This module does not establish concrete stage implementations,
secondary effects, rollback or whole-import equivalence.
