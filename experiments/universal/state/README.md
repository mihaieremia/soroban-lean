# Ledger read and shared borrow

This is conditional evidence for the [x.3 callback](../BOUNDARY.md).
It does not certify the complete import.

From the repository root with the pinned Charon, Lean and cached Cargo sources,
choose a new output directory.

```sh
python3 -B experiments/universal/state/check.py --out .srbl/ledger-borrow
python3 -B experiments/universal/state/controls.py .srbl/ledger-borrow
```

[host.rs](host.rs) calls the registry dependency's generic helper so Charon
can extract it. It is an extraction root, not the implementation of x.3.
The executor starts directly at the nonlocal `Host::with_ledger_info` body.
The host lock changes only the root package name. The runner checks the source
hashes, macro origin, full structured LLBC except destination options, visited
function identities and generated Lean source. It builds the proof audit
from source and checks all five elaborated theorem types.

Aeneas does not translate this graph directly. The host contains dynamic
trait fields, and a pure representation of a shared Cell would omit changes
to its counter. [lower.py](lower.py) is a small trusted symbolic executor
specialized to this pinned LLBC. It interprets the normal-return statements
and recorded borrow guard drops, carries the counter through the primitive
Cell operations, and visits each combination of the signed comparison and
Option discriminant. It keeps both the ledger value and the counter symbolic.
The output records each visited function by LLBC identifier. The pinned origins
distinguish 19 executed bodies from 11 primitive or callback boundaries.

[BorrowProof.lean](BorrowProof.lean) checks every 64-bit counter, every
optional ledger and arbitrary remaining state. It proves the exact signed
admission condition, subtraction safety, the action and diagnostic arguments,
restoration of the counter, and correspondence with `LedgerBorrow.run`.
Successful getters preserve the whole frame. An absent ledger reports via
`Host::err` while the shared borrow is held. A rejected borrow reports via
`Host::error` at the original count. The two paths allow different changes
to the non-ledger state through an explicit report parameter.

## Remaining assumptions

* Charon, the pinned lowering and specialization of trait calls are trusted.
  This is not a verified general LLBC interpreter. The pin protects the exact
  graph, including local IDs, type layout, constants and dead branches.
* Represent a live Host by its ledger RefCell, counter and other state. Assume
  valid shared references, field projections, Cell get/replace, wrapping
  arithmetic, non-null pointer construction, Rc and Ref dereference, empty
  slice coercion, identity error conversion and trivial closure destruction.
  Raw memory safety and physical object identity are outside the projection.
* The getter closure is pure and returns success. Its actual implementation
  must be linked independently. The reporting hooks return normally, may
  change other state and leave the ledger cell and borrow count unchanged.
  The proof does not establish those properties of diagnostics or account for
  panic unwinding, leaked guards, fuel, callback registration or rollback.
* The accepted host build is x86_64 Linux. The generated release path assumes
  checked subtraction succeeds. `LedgerBorrow.release_safe` discharges this
  for every successful shared borrow in the model.

Negative controls cover missing structured bodies, a changed macro source,
deleted releases, a wrong diagnostic and a changed post-borrow count.
