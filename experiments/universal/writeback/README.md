# x.3 budget writeback through shared references

Run the [meter](../meter/README.md) and [fuel-flow](../meter/flow/README.md)
checks first. From the repository root, use their pinned toolchain and a
fresh directory.

```sh
python3 -B experiments/universal/writeback/check.py --flow .srbl/x3-flow --out .srbl/x3-live
python3 -B experiments/universal/writeback/controls.py .srbl/x3-live
```

The runner extracts the actual 30.0.1 `Budget::bulk_charge` and
`Budget::charge` methods at budget.rs lines 1388 and 1404. It independently
checks the target, LLBC, method origins and four execution paths. The
fuel-flow bundle supplies three pinned source files only. The runner
rebuilds the parent's Lean modules, rechecks all parent theorem types,
and compiles the new modules in `lean/`. Import `LiveProof` from that
directory for the claims below.

## How mutation reaches the same allocation

[lower.py](lower.py) reuses the [ledger interpreter](../state/lower.py)
for structured statements, enum cases, constants and local values.
A symbolic place stores its projection path from the incoming Rc allocation.
The LLBC bodies for Rc dereference and inner access project the cell at
field 2. Its borrow flag is at path (2, 0), its mutable payload at (2, 1).
The checker follows this place through the RefMut construction, the
mutable dereference and the actual receiver of `BudgetImpl::charge`.
It rejects calls through other places and changes to the observed field
layout. It also executes the RefMut and BorrowRefMut drop glue.

The executor enumerates the two branches of the extracted zero test on the
borrow counter for each entry point. On conflict the LLBC constructs the
Context/InternalError pair and returns without changing either field.
On success it replaces the flag with −1, passes the cell's value to the
independently translated budget implementation, writes the returned value
to the same allocation and restores the counter. Both the charge result
and the entire new budget are symbolic. The generated code passes the
status back unchanged and performs writeback before returning either
success or failure. Negative controls remove a drop, alter the Rc field,
make drop opaque, and check Lean rejects an otherwise well-typed program
that discards the new value just on errors.

## Proved properties and remaining assumptions

[LiveProof.lean](LiveProof.lean) covers arbitrary live cell identifiers,
64-bit counters, budget payloads, cost types and bulk iteration counts.
The `status` theorem links both results to the existing shared snapshot
translation. `observe` proves that every alias sees the new payload, other
cells remain unchanged and all flags are restored. `retained` specializes
this to an actual extracted inner charge returning an error.
`prefix_correct` composes settlement and dispatch on the same live cell,
including the fuel counter on both early exits. Charges have no input
parameter in this import. `counter_safe` checks signed arithmetic bounds.

The specialization trusts Charon, the symbolic interpreter and the parent
meter adapters. It assumes a valid live Rc allocation, preservation of
addresses by pointer casts and NonNull operations, and the ordinary field
semantics of UnsafeCell and Cell get/replace. It supplies the pointer and
the enabled store. The link to the mutable charge uses the pinned
budget.rs source, method origin and the parent's extracted implementation.
It projects error values to XDR pairs and does not model diagnostics,
allocator behavior, unrelated VM effects or panic unwinding. The full
registered callback and transaction rollback are outside this component.
There is no complete import credit.
