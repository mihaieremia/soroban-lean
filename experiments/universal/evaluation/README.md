# Checked execution of the projected ledger sequence callback

The parent run compiles this evaluator with the fresh correspondence,
machine, dispatch, trace and diagnostic modules. The outer Aeneas result
distinguishes translation-level failure from a normal callback that returns
a trap. The theorem covers successful words and error results with post-state.

- [Evaluate](Evaluate.lean) runs the extracted fuel operations and mutation,
  getter, trace gate, error augmentation, validation, marshalling and caller
  lookup. The proofs specialize them to their reached input types. Unreachable
  fallback paths such as a non-I64 marshalled U32 are eliminated by proof.
- [Execution](Execution.lean) threads those computations through the state,
  including the trap payload route, refill and cleanup. The replay removes
  the dispatch debit and requires the totality and result proof to fail.
- [EndToEnd](EndToEnd.lean) relates this execution to the context using the
  remaining callback, diagnostic, cleanup and representation hypotheses.
- [Dependencies](Dependencies.lean) traverses the actual proof term through
  theorem references, rechecks its axioms and requires the closed-certificate
  gate to reject the conditional composition. The parent records the reachable
  pinned theorem names separately from the other replayed statements.
  Definitions and instance bodies are outside that traversal.

## Remaining scope

The Aeneas projections and the specialized control graph stand in for native
execution. The Rust allocator, physical references, dynamic hooks, state
changes during error handling, abrupt termination and outer rollback still
need correspondence. The theorem assumes the remaining [machine
relations](../correspondence/Correspondence.lean) and takes the implementations
of those external effects as inputs. It does not certify the import.
