# Caller construction and lookup for x.3

Run with the offline prerequisites of [the getter extraction](../body/README.md)
and an unused output path.

```sh
python3 -B experiments/universal/caller/check.py --out .srbl/x3-caller
python3 -B experiments/universal/caller/controls.py .srbl/x3-caller
```

The runner regenerates the getter proof from scratch, pins the production
dispatch callback to the same MIR as [the dispatch component](../dispatch/README.md)
and extracts `VmCaller::try_mut` from the default Wasmi build of
soroban-env-common 30.0.1. The wrapper only makes this method reachable.

## Evidence

* The dispatch projection follows all ordinary structured branches and
  checks uses of the caller locals. It identifies the move of local 1 after
  refund, the Some and VmCaller constructors, both mutable references used
  for the getter and the final mutable borrow of the same local 39. There
  are 127 syntactic normal paths, including infeasible branches. Five omit
  construction, 32 exit after invoking the getter and 90 reach lookup.
* Before any lifetime abstraction, the checker inspects the exact mutable
  places in the structured `try_mut` body. Local 2 references the wrapper's
  Option field. The Some arm borrows its payload into local 3, reborrows
  that place into local 4, then returns Ok of that reference. It checks the
  discriminant, field numbers, reference kinds and return constructor.
* [Preserve.lean](Preserve.lean) checks that the projected lookup paths have
  the required construction and borrow order. For every caller token the
  extracted getter preserves the wrapped caller across the arbitrary
  ledger accessor. Both ledger success and ledger error lead to a successful
  lookup when the callback reaches this operation. The backward function
  stores the updated caller when the mutable borrow is returned.

## Trust boundary

The raw Aeneas translation fails on the mutable lifetime nested inside the
returned reference. The runner treats the interior of a Wasmi caller as an
opaque token by changing only the inner lifetime summaries of Caller and
VmCaller from Mutable to Shared. This leaves the outer mutable borrows,
function bodies and return-place operations unchanged. The original and
transformed MIR are pinned separately. The error carrier and constructor
are arbitrary, since the initialized-caller proof never needs the None arm.

This is conditional evidence. Trust includes the structural LLBC projection,
the token abstraction and the extraction toolchain. The path analysis does
not interpret unrelated instructions, lifetime markers, branch feasibility,
unwind edges or host state. The proof preserves the caller value, without
claiming that resources reachable through its references remain unchanged.
It does not prove the surrounding callback, traces, fuel or rollback.
