# Trace gate borrow effects

The [parent replay](../README.md) compiles this extension against its
fresh delivery modules. It checks six theorem types and requires Lean to
reject the omission of the shared hook guard release.

[Cells.lean](Cells.lean) interprets the events from the extracted
`tracing_enabled` decision with separate signed 64-bit counters for the
disable flag and hook. It uses the checked RefCell wrapping test and
release bounds. A busy disable cell still allows a hook read. A busy hook
cell prevents invocation. All projected gate paths restore both cells
before a lifecycle helper executes.

The composition specializes both sites in the getter simulation. It keeps
a simulation assumption for the callback itself, including any effects
between the two sites. The proof assumes distinct fields, normal execution
and a state-neutral drop for the failed hook borrow. It does not claim
that hook invocation leaves the host unchanged.
