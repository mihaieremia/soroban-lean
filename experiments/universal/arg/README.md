# The ledger read, validation and return word

The [integrated runner](../run.py) builds three layers in fresh directories.

1. `check.py` extracts the implementation of CheckedEnvArg for U32Val
   and the EnvBase default check_val_integrity. Charon marks the Host
   implementation as reusing the default. The checker verifies the method
   and trait IDs and pins the original MIR and translation. The specialized
   slice keeps the clone and conversion bodies and instantiates the default
   with the [validator](../../admission/README.md) and
   [object conversion](../../object-codec/README.md). Host operations for
   invalid data and object checks are universal parameters. The Lean proof
   shows that neither branch runs for any sequence number.
2. `joint.py` recompiles 19 modules. The getter feeds its actual word into
   validation and the result of validation feeds the relative conversion.
   `SequenceResult.borrowed` covers the busy, missing and readable ledger
   cases with diagnostic state supplied by the caller. A negative control
   substitutes the protocol version for the sequence in the expected word.
3. `compose.py` recompiles 30 modules including the joined simulation, pure
   augmentation and trace gate. `Traced.compose` proves equality of the
   scheduled steps under named assumptions. It identifies the ledger at
   read time, even if an entry hook changes it. `Checked.compose` also proves
   the stronger entry-time claim under explicit preservation assumptions.

Each layer pins the generated inputs and theorem types. For compatibility
between independent Aeneas extractions, the runner separates crate names
and enum names that would otherwise create conflicting global instances.
These namespace changes are pinned separately. The proofs inherit the
trust assumptions of the source modules and the Python projections.
Operations on shared state are represented separately from pure results.

The six remaining step obligations in `Traced.Rest` concern fuel return,
dispatch charging, escalation, caller access, refill and cleanup. Trace
observations, event effects, hook calls and diagnostic state require
simulation hypotheses. A proof of the schedule alone cannot establish
the binding of the production callback, state representation, or frame
conditions required by the [certificate boundary](../BOUNDARY.md).
