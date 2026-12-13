# Typed x.3 dispatch operands

Use a [caller replay](../caller/README.md) and its [selection replay](../selection/README.md)
with the pinned production dispatch LLBC. Choose a fresh output directory.

```sh
python3 -B experiments/universal/operands/check.py \
  --selection .srbl/x3-selection --caller .srbl/x3-caller \
  --out .srbl/x3-operands
```

The runner checks both reports, the x.3 dispatch MIR digest, and the Lean
sources of all imported proofs. It recompiles them in a new directory without
reusing prior Lean objects. The generated module is `Generated.lean`.
The [typed operations](Operands.lean) expose the host, caller, state, host
error and trap types separately. The entry point takes operations, a caller
and an initial state. It has no branch observation parameter.

## What is checked

[compile.py](compile.py) follows local assignments, references, dereferences,
enum payload projections, result forwarding, map_err conversions, promoted
constants and call arguments on normal edges. Guard expressions inspect
the actual operation result. The refund writes back the caller wrapped for
the getter. The getter writes back the wrapper used for the final lookup.
The trace hook receives the getter's result. The marshaller receives the
checked value. The pending return or trap survives only a successful caller
lookup and refill.

Each execution has a dependent Lean type indexed by the existing selection
graph. Branches must produce the continuation for the correct site and edge.
The result includes the returned bits or trap, and final explicit state.
The [proof](OperandProof.lean) establishes for every implementation of the
typed operations and every initial state and caller that

* reconstructing observations from the selected edges reproduces the exit
  and caller-local trace on the independently projected graph,
* the returned value or trap and final state agree with the separate
  [normal form](Normal.lean),
* successful returns and caller lookup agree with the source-level phase
  conditions under these reconstructed observations.

Two controls mutate the original LLBC before generating Lean. The first
routes the pre-validation value to the marshaller. The generated program
still type checks, but the normal-form proof must fail. The second swaps
the return tracing gate's true and false edges. The execution's graph
index must reject the modified program.

## Limits

The Python translation, compiler extraction and upstream assumptions
remain trusted. The proof quantifies over the operations, including their
state transitions, code conversion and trap constructors. Their equality to
production implementations is a separate obligation. The translation
abstracts object representation and Rust lifetime details. It treats shared
references as projections, models mutable updates explicitly, and expects
externally visible effects of a consumed caller in the state parameter.
The other Wasmi value variants are grouped together at the I64 test.
Unwind edges, implicit destructors and outer rollback are outside this
component. It confers no complete import credit.
