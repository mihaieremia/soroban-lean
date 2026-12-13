# Production host frame exit

Run from the repository root with a fresh output directory and offline Rust and Lean dependencies.

```sh
python3 -B experiments/universal/pop/check.py --out .srbl/universal/pop/replay
```

The runner invokes the existing production event journal extraction and
replay, then extracts six additional methods from soroban-env-host 30.0.1.
It compares the normalized LLBC digest, generates two instruction lists,
checks 15 theorem types and standard axioms, and requires Lean to reject
three independently compiled mutations. The controls exchange storage
and event order, omit authorization restoration, and omit memory refunds.

## Boundary

`Failure.Pop.exitFrame` receives the completed result and state of the
**enclosing function**, after any callback cleanup. The input must already
contain effects such as consumed CPU and emitted diagnostics. An inner
callback trap can be handled by the enclosing function. Only an enclosing
frame failure selects the rollback list. No theorem equates a callback
trap to an automatic frame rollback.

| Production file and line | Checked projection |
| --- | --- |
| host/frame.rs 455, 466 | with_frame delegation, invocation before result selection, persist and reload order, four is_err branches selecting Some or None, final depth check |
| host/frame.rs 253 | pop context, restore only Storage.map on failure, mark event suffix, pop auth, check missing context, refund nonzero linear memory |
| auth.rs 1719 | restore a supplied snapshot before auth stack pop, skip empty stack, update account then invoker trackers |
| budget.rs 1523, budget/dimension.rs 160 | exclusive budget access, saturating net memory subtraction with peak retained |
| events/internal.rs 197 | event marking via the separately replayed Failure.Journal.rollback |

The LLBC path counts are syntactic. The scanner follows nested branches
and continuations, skips auth loop bodies, checks selected field transfers
and call order, and locks the complete graph. Lean interprets the generated
lists with explicit guards. This trusted partial projection does not prove a
general Rust-to-Lean translation.

## Reading the theorems

* `Outer` provides normalization of successful values including returned
  errors, persistence, optional reload, and the fallible stack access and
  lifecycle hook before pop. A failing hook leaves its own state and exits
  without pop. Persistence or reload errors select rollback if the hook succeeds.
* `Quiet` requires all modeled pop operations and depth access to succeed.
  Under this condition with a matched frame and depth, `rollback_state`
  and `commit_state` specify the whole projected result. `effects`
  additionally uses the production journal proofs to establish the exact
  failed suffix and preservation of every payload. Net memory decreases
  with saturation on either path. Peak, footprint, host objects and every
  other field stored in the opaque remainder retain their post-hook values.
* Fallible stages consult `Ops.fail` at the intermediate state. The supplied
  first error and partial state become the result. `events_failure`,
  `restore_failure` and `refund_failure` pin the ordering. An unmatched
  context is reported after authorization. A depth mismatch is reported
  after the refund. Error reporting can have effects.
* The state uses a top-first list, natural numbers for valid unsigned
  amounts, an auth stack depth and opaque tracker state. The caller must
  supply faithful maps, snapshots and trackers. Operations are parameters
  for a given frame and may capture that frame's rollback point and popped
  context. Successful tracker callbacks cover borrowed-account skipping
  and invoker pruning. They must change only the represented trackers.
  Their internals and diagnostic effects on failure remain assumptions.

Entry, snapshot creation, native memory, exact borrow failures, tracker
internals, panic and unwind paths, and conversion of actual VM results
remain open. This component grants no complete import credit.
