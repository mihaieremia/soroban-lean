# x.3 diagnostic shadow budget

Run from the repository root with a matching fresh delivery replay, the pinned
Aeneas installation, Rust sources and cached Cargo registry. Use a new output
directory. Diagnostics extensions can then import ShadowFlow from that directory.

```sh
python3 -B experiments/universal/shadow/check.py \
  --delivery "$bundle/delivery" --out "$bundle/shadow"
```

The runner checks delivery pins and source hashes, extracts the locked host
30.0.1 dependency with precise drops, and verifies the entire structured LLBC
except output location options. The register inventory covers the outer
with_shadow_mode, both closures, the with_mut_budget adapter, Rc dereference,
RefCell acquisition and RefMut release. The structural projector matches
these register paths, then lowers both limit calls and the borrow, writeback
and release sequence to ShadowExtract.lean. The generated code reuses the
extracted BudgetDimension.check_budget_limit implementation and the typed
BudgetWriteback heap. Controls substitute CPU for memory in the second check
and force a false shadow bit through the projector into the unchanged Lean
proof. A report is emitted only after both are rejected.

## Checked results

* ShadowBudget.enter p h returns (runClosure, previousMode, updatedHeap).
  It saves the previous bit before setting shadow mode. It checks CPU first,
  then memory on CPU success. RefMut is released on both error paths.
* ShadowBudget.leave p previousMode h attempts to restore the previous bit.
  An initial borrow conflict skips the callback and the second borrow also
  fails on that unchanged heap. A conflict at exit preserves the callback
  heap, including its current mode.
* ShadowBudget.run_correct discards callback status while retaining changes
  to the heap. ShadowBudget.nested proves restoration to the outer shadow
  mode when the inner callback returns the allocation free.
* ShadowBudget.resource_preservation proves ordinary counters, peaks, models,
  limits, tracker data, fuel costs, depth limit, borrow flag, previous mode and
  other allocations stay unchanged for finite compositions of no-input
  charges and nested shadow scopes. A failed charge may still advance one
  or both shadow counters. The theorem leaves both shadow counters observable
  in the returned heap.

This is conditional evidence. The Rust compiler, Charon, register projection,
valid shared allocation, standard pointer, Result and Cell operations and
budget-neutral effects of dropped return values and captures are trusted.
The normal-return model excludes unwinding. The arbitrary callback theorem
does not imply arbitrary callbacks preserve ordinary resources. That requires
a separate premise or an instance of the proved Safe grammar. Charges with
input-dependent pricing, full host diagnostics and the complete x.3 import
remain outside this certificate.
