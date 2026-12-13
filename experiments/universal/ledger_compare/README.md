# Production footprint comparator and search loop

The [ledger access replay](../ledger_access/README.md) originally supplied
binary search as an external callback. This extension extracts and checks
the actual production loop, comparison closure, key dispatch and
contract-data tuple comparison. The result remains a **conditional
component**. It adds zero complete host imports.

## Offline replay

Start with the two Rust extraction outputs from the ledger access replay.
A prebuilt Lean object is never imported from those outputs. The extension
rebuilds the prior Lean proofs from source in its own fresh directory.

```sh
parent=.srbl/fresh-ledger
out=.srbl/fresh-comparison
python3 -B experiments/universal/ledger_compare/replay_compare.py \
  --access "$parent/access" --metered "$parent/metered" --out "$out"
python3 -B experiments/universal/ledger_compare/negative.py "$out"
```

The runner checks the locked crates, default-feature x86_64 Linux host
30.0.1, original six wrapper roots, normalized LLBC, method origins,
generated Lean program and elaborated statements. It preserves the
Charon warnings about trait variables in `host/error.rs`. Those warnings
and the trusted compiler and LLBC lowering remain part of the evidence
boundary.

## What was extracted

The extended graph must contain the following direct calls.

```text
Footprint::enforce_access
  MeteredOrdMap::get
    MeteredOrdMap::find
      binary_search_by_pre_rust_182
        find closure FnMut::call_mut
          Compare<Rc<LedgerKey>>
            Budget::compare(LedgerKey)
```

[project_compare.py](project_compare.py) specializes the closure for all
100 pairs of XDR ledger-key tags, both with and without a prior error.
It explores every ordering and error result of each of the six external
field comparison operations, including all 64 choices for the contract,
key and durability fields of matching ContractData entries. This yields
272 branches with symbolic payloads. The executor checks both operand
identities at every call and the exact Storage/InternalError word for
an unsupported key. Different supported tags compare their extracted
discriminants. An error is captured in the mutable slot and the closure
must return Equal, causing the loop to exit before `find` returns the
original error. This justifies collapsing that sequence to an immediate
error in the generated projection.

[binary_loop.py](binary_loop.py) executes one arbitrary loop iteration
with symbolic bounds and recovers the raw midpoint, checked additions,
subtraction, probing index and branch updates. [generate.py](generate.py)
emits the dispatch table and loop program. The projection forgets the
insertion index on misses, which `MeteredOrdMap::get` discards. It makes
no claim about insertion semantics. Its fuel-zero fallback is unreachable
from the chosen length plus one bound by the induction in
[CompareProof.lean](CompareProof.lean).

## What Lean checks

* All tag pairs agree with the separately written ranking and dispatch
  specification. Unsupported keys fail without consulting payloads.
* ContractData compares contract, then key, then durability, preserving
  intermediate state and stopping at the first difference or error.
* For every valid 64-bit search interval the midpoint is in bounds, checked
  arithmetic is safe and the recursive interval decreases.
* Induction connects the extracted loop to a range-based search over
  arbitrary stateful comparisons. A second theorem relates the result to
  `MapModel.find` whenever the stateful comparisons agree with that model,
  including errors.
* The combined footprint theorem includes both charge sites and the
  comparison effects in the permission decision.

Nine new theorem types are checked alongside the fifteen parent statements.
Lean rejects changes to field order, the returned index or the retained
error state. The independent controls recompute the extraction and reject
a missing closure, incorrect field projection, wrong probe index and two
changes to the closure's error exit.

## Outstanding boundaries

The typed key representation, Rust references, native arithmetic and
comparison primitives, slice dereference and error-slot writeback remain
trusted projections. The six payload comparisons (account, trustline,
contract code, address, ScVal and durability) are stateful parameters.
Their specific implementations, recursion depth, costs, budget transitions
and normal-return assumptions still need refinement. Reachable sorted
map contents, complete Rust memory correspondence, subsequent error
decoration, unwind, dispatch and rollback are separate duties.

## Refining the fixed-payload charges

A second entry point runs the same clean comparator replay and then
refines the fixed-payload portion. Use a fresh output directory.

```sh
python3 -B experiments/universal/ledger_compare/replay_fixed.py \
  --access "$parent/access" --metered "$parent/metered" --out .srbl/fresh-fixed
```

[fixed_projection.py](fixed_projection.py) executes the five concrete
comparison wrappers, their `FixedSizeOrdType` methods and their
declared-size initializers. It resolves `size_of` from the extracted
x86_64 layout, checks the debug comparison and traces both a rejected
charge and each successful ordering for every type.

| Payload | Native bytes | MemCmp input |
|---|---:|---:|
| Account ledger key | 32 | 32 |
| Trustline ledger key | 77 | 77 |
| Contract code ledger key | 32 | 36 |
| Contract address | 48 | 48 |
| Durability | 4 | 4 |

The MemCmp column gives bytes passed to the production charge method.
It does not specify the resulting CPU or memory debit.
[FixedProof.lean](FixedProof.lean) checks three more statements covering
the amounts, state retained on charge failure and the order of effects
when comparing contract data. The runner rejects two altered LLBC
inputs and two changed Lean projections. Its report is `fixed.json`.
Native derived Ord implementations, the variable-sized ScVal comparison
and actual budget transitions remain external. All earlier trust
boundaries still apply.
