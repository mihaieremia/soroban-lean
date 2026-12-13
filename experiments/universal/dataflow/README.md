# Typed callback and schedule

The [runner](check.py) recompiles the extracted callback program and its
branch proofs against the same scoped modules as the getter. It reuses the
fresh delivery, trace, lifecycle and escalation modules of the parent run.
It checks 13 statements and requires rejection of a return changed to zero.

[Data](Data.lean) supplies operations to the callback graph. Gate observations
come from the two host fields, trace messages go through the extracted
lifecycle helpers, and the getter supplies a tagged U32. The return hook
receives the original sequence or pending HostError. [Connect](Connect.lean)
compares the graph and schedule phase by phase. It includes a refill failure
overriding an earlier pending result. [Integrated](Integrated.lean) specializes
diagnosis and escalation, then compares projected state, errors and successful
ABI bits with the Lean context.

## Trust

The operation adapter represents the root host by its projected state. The
fuel counter in that state is authoritative. The adapter updates the projected
caller on writes. It assumes caller attachment and does not justify physical
aliasing or raw handle counts. It specializes identity augmentation, validation
and marshalling to the reached U32 path. Its successful caller lookup applies
only after passing a present caller through the getter. The fallback trap and
signature values remain arbitrary.

The result theorem still requires simulation for dynamic callbacks, diagnostic
stages, charge error construction and cleanup. The extraction and operation
adapters remain part of the trust boundary. See [the combined machine
proof](../correspondence/Correspondence.lean) for the allocation projection.
