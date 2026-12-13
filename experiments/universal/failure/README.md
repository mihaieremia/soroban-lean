# Failure and escalation on x.3

Run from the repository root with the pinned tools in `AENEAS_HOME`, cached
dependencies and an unused output path.

```sh
python3 -B experiments/universal/failure/check.py --out .srbl/x3-failure
python3 -B experiments/universal/failure/controls.py .srbl/x3-failure
```

The runner uses the default production features and host30 lock for 30.0.1.
It checks both LLBC digests after removing only output paths, the generated
Aeneas and projection files, pinned source files and eight theorem types.
Read the report's assumptions alongside the status.

## What was checked

* The production conversion of Context/InternalError gives payload
  30064771587 and the Lean decoder returns type 2, code 7. Both a missing
  ledger and a failed ledger borrow select these codes in the Rust source.
  This proof checks the encoding once the codes are selected.
* `HostError::from(Error)` retains the exact error with empty debug info.
  `Host::maybe_get_debug_info` returns none under the pinned features, and
  `augment_err_result` preserves an arbitrary existing success or failure,
  including any existing debug info. The runner replaces the two opaque
  type declarations Host and DebugInfo by universal Lean type parameters.
  No operation is replaced. These types are never inspected.
* The LLBC projection checks all four copies of the error branch following
  augmentation in the generated x.3 callback. It checks the source of the
  copied error field, conversion to the pending trap, the caller and refill
  branch tests, residual destinations and return of the pending trap.
  Lean checks the resulting trees with arbitrary effectful adapters.
  Caller acquisition failure stops before refill. Refill failure supersedes
  the pending trap. If both succeed, the pending trap is returned. Each
  exit retains its own post-state. The frame theorem applies only to
  observables proved preserved by all three adapters.

## What remains open

The projected tree begins once the host function has returned an error and
any return trace hook has succeeded. It does not cover trace hooks or
unwinding. The specialized Python projection and the translation tools
are trusted. Called operations, including the actual HostError to Trap
mapping and any destruction effects, require further refinement proofs.
The branch proof uses their converted trap and state results.

Empty debug info does not imply an empty diagnostic stream. In host/error.rs
282–302, `Host::error` attempts a mutable events borrow in debug mode.
Failure to acquire that borrow suppresses recording. In events/diagnostic.rs
62–101, a successful attempt still requires shadow budget, contract ID,
topic and message construction and event insertion. These effects, including
nested shadow-mode and tracing state, are open. The adapter can change any
part of its state. In particular no theorem here claims an unchanged budget.

The callback does not pop the caller frame. The outer `with_frame` failure
path in host/frame.rs 607–613 invokes `pop_context` with a rollback point.
That path can itself fail while restoring storage, marking the event suffix,
restoring authorization or refunding transient memory. There is no implicit
restoration of fuel or charges in the callback projection. This directory
does not confer complete import credit.

## Outer event rollback

```sh
python3 -B experiments/universal/failure/journal.py --out .srbl/x3-journal
```

This separate component starts at the private production
`InternalEventsBuffer::rollback` method. Charon extracts the loop in
events/internal.rs 197–205. The pinned projection checks the skip argument,
iterator operations, exhaustion branch, tuple field assignment, status variant
and success exit. We trust the projection and standard mutable iterator
semantics. The projected iteration has a generic payload and one status flag.

Lean checks that every payload remains in order, prior events retain their
status, all subsequent events are marked failed, and repeated rollback
has the effect of rolling back to the earliest mark. These laws include
diagnostic payloads. The contract-event specialization matches
`Events.Buffer.rollback` for every mark, including marks past the end.
The frame controller still needs to establish when this loop runs and
whether the remaining rollback operations complete.

## Diagnostic error projection

```sh
python3 -B experiments/universal/failure/diagnostics.py --out .srbl/x3-diagnostics
python3 -B experiments/universal/failure/effect_controls.py .srbl/x3-diagnostics .srbl/x3-journal
```

The diagnostic run builds a fresh prerequisite using `check.py`. It then
extracts the production ErrorHandler closure and its diagnostic call tree
from Charon using a wrapper that imports the public trait. The projection
checks the captured error, initial and replacement HostError data flow,
the events borrow arms, debug and shadow operation order, seven fallible
construction calls and the final metered push. It checks the initial event
status is successful. Outer rollback can subsequently change that status.

The Lean proofs use the extracted release-build operations for the initial
error and debug snapshot. They quantify over stateful adapters for nested
debug guards, shadow accounting, event borrows, allocation and construction.
Skipping diagnostics, failing to borrow events or failing construction can
leave different states. None changes the error payload in this projection.
The Boolean output describes the one explicit push, excluding secondary
events emitted from dependencies. All adapter states must still be related
to the concrete production host. No assumption of exact topic bytes, shadow
costs, or absence of other diagnostics is discharged here.

The projection is specialized to the pinned normal LLBC flow. In particular
it uses trusted gate and stage semantics. Direct Aeneas translation of the
mutable ErrorHandler closure failed in this toolchain, so the certificate
keeps diagnostic effects conditional. The evidence does not establish a
universal production import.
