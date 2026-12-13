# Trace gate for x.3

Run `python3 -B experiments/universal/trace/check.py --out .srbl/trace-check`
from the repository root with a fresh destination and pinned offline tools.

The normal edges of the production Host implementation of tracing_enabled
are projected directly from Charon's structured MIR. Aeneas does not support
the dynamic trait in the hook field. The pinned specialized lowering follows
switch discriminants, fallbacks and early returns. It records both shared
borrow attempts, successful releases and dropping the hook borrow error.
It abstracts storage liveness, fixed projection and move instructions and
dereferences. It does not interpret unwind edges. The runner mutates a
decision and requires Lean to reject the changed program.

An inaccessible disable flag does not by itself suppress tracing. A readable
true disable flag prevents the hook lookup. An inaccessible or absent hook
suppresses the call. The theorem quantifies over state changes by the recorded
events and an arbitrary callback result. It does not justify those primitive
effects, trace event construction, a second borrow by the lifecycle helper
or an assumption that hooks are disabled. Re-evaluate the gate at both sites.
