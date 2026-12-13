# Composing production callback obligations

This is **conditional evidence** for the [x.3 boundary](../BOUNDARY.md).
It does not certify a production import. Run from the repository root with
the locked dependencies cached locally, the Lean bridge built and Aeneas in
`AENEAS_HOME`. Use a new directory each time.

```sh
work=$(mktemp -d)
python3 -B experiments/universal/refinement/bridge.py --out "$work/combined"
python3 -B experiments/universal/refinement/controls.py "$work/combined/refinement"
python3 -B experiments/universal/refinement/bridge_controls.py "$work/combined"
```

For the composition theorem alone, run
`python3 -B experiments/universal/refinement/check.py --out "$work/theorem"`.
The runner resolves the production interface offline, checks the dispatch and
interface source hashes, and emits `Sequence.lean` and `Sequence.olean`.
The getter template accepts only locked zero-argument U32 ledger calls with
no additional protocol guard. Only x.3 is enabled.

The bridge runner accepts existing `--body`, `--state` and `--refinement`
directories as an alternative to fresh extraction. It verifies their pin
sets and recompiles the eight modules in a clean output directory from
pinned source. It never imports their supplied oleans. Reusing an output
does not independently reproduce the earlier Rust extraction. Use the
default fresh mode when testing that connection.

## What is proved

[Simulation.lean](Simulation.lean) treats every operation as a transition
returning state even when the result is an error. The phase ordering follows
`soroban-env-host-30.0.1/src/vm/dispatch.rs`. An early failure retains its
state and skips the remaining work except cleanup. A pending host error
passes through tracing, augmentation, escalation, caller access and refill.
A failed refill overrides the pending outcome. The simulation theorem
requires a separate state-preserving correspondence for each phase. It
also requires an explicit frame proof for each protected field at every
phase, on both ordinary and exceptional paths.

The [generated theorem](Getter.lean.in) `SorobanUniversal.Sequence.compose`
connects these duties to registration and the actual callback. Its conclusion
includes the exact result or trap, equality of all declared observations,
post-state representation, frame preservation, and the canonical U32 encoding
of the getter applied to the entry ledger on every success. The representation
supplies a projected model state for **every** production state in the supplied
type. Witnesses of both success and failure are required. The theorem still
has hypotheses. In particular, it does not choose the actual state types,
prove that a projection captures every caller-visible effect, or establish
that production code implements the supplied phases.

[BodyBridge.lean](BodyBridge.lean) instantiates the accessor parameter of the
[extracted getter](../body/GetterProof.lean) with the result of the separate
[borrow schedule](../state/BorrowProof.lean). It proves that the model's body
returns the matching result and carries the corresponding diagnostic state,
including the exact borrow count seen by each error constructor. The extracted
caller and backward function are preserved. The projected theorem requires
the production and model diagnostic callbacks to agree on the error payload
and projected post-state. Neither the abstract accessor nor the callbacks
constitute an extraction of the complete mutable host.

Both reports leave production equivalence open. Component type pins, a
standard-axiom audit and negative controls are necessary checks. A concrete
closed theorem with the complete dependency and observation evidence remains
necessary for credit.

## Installing the body and augmentation

For the additional [joined theorem](Joined.lean), run the following in a
fresh directory. Optional `--bridge` and `--failure` arguments can point
to already checked output directories. With no arguments besides `--out`
the script runs both prerequisites first.

```sh
python3 -B experiments/universal/refinement/joined.py --out "$work/joined"
python3 -B experiments/universal/refinement/bridge_controls.py --joined "$work/joined"
```

The runner recompiles eleven pinned Lean files. Two copies of the Rust
`Tag` type would otherwise generate the same root discriminant instance.
The runner renames only the fully qualified Lean type in the failure
translation to `FailureTag`, counts its uses and checks both digests. It
also verifies all 30 imported theorem types and the four local statements.

`SorobanUniversal.Sequence.Joined.compose` installs the no-argument
admission, synthesized accessor with extracted body, and the extracted
default-feature error augmentation. Every successful return is the exact
U32 encoding of the sequence in the caller's entry frame. The statement
also contains the getter result relation for every possible body-entry
state and the exact augmentation result for every pending word or error.

Ten phase simulations remain parameters in `Joined.Remaining`. They concern
entry, fuel return, dispatch charging, return tracing, return validation,
marshalling, escalation, caller access, refill and cleanup. Production state
projection, diagnostic effects, frame proofs, registration and equality of
the actual callback with the installed phases also remain open. No result
here establishes termination or the absence of unwinding in opaque Rust
operations. These reports must never be treated as closed certificates.
