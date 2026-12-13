# Conditional x.3 machine correspondence

[Correspondence.lean](Correspondence.lean) combines the typed allocation
model, the extracted dispatch graph with specialized operations and the
Lean context. The [parent run](../README.md) checks three statements against
fresh upstream modules and rejects a final reference count off by one.

- `dispatch` equates the represented callback's result and projected post-state
  with the typed graph followed by cleanup. The caller comes from the
  starting store and host allocation.
- `compose` relates that execution to the context and identifies successful
  words with the ledger sequence at read time.
- `balanced_dispatch` applies the normal clone and release rules, on success
  or trap, with an explicit live, nonsaturated count and preservation of
  allocation identity through the external operations.

The premises in `Related` still have to be established for the live host.
In particular, pointer validity, dynamic callbacks, error effects and cleanup
are unresolved. Saturation, unwinding and last-owner destruction cannot be
excluded by choosing convenient inputs. The typed execution is a projection
of the pinned implementation. None of these statements supplies a complete
import certificate under the [frozen boundary](../BOUNDARY.md).
