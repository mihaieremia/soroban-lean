# x.3 secondary trace borrow and event delivery

From the repository root with the pinned Charon, Lean and cached Cargo
dependencies available, choose a fresh directory.

```sh
python3 -B experiments/universal/lifecycle/check.py --out .srbl/x3-lifecycle
python3 -B experiments/universal/lifecycle/controls.py .srbl/x3-lifecycle
```

[host.rs](host.rs) calls both production EnvBase methods. The projection
begins with the nonlocal bodies at host.rs lines 916 and 920 in
soroban-env-host 30.0.1. It follows construction of EnvCall and EnvRet
through call_any_lifecycle_hook at line 4047 and its second attempt to
borrow the trace hook. It does not assume the initial tracing decision
guarantees the second borrow. The [primary gate](../trace/README.md) is a
separate component.

[lower.py](lower.py) reuses the [ledger interpreter](../state/lower.py)
for structured LLBC. It executes the generated trace_hook accessor, the
shared RefCell counter test, result forwarding, conflict diagnostic and
drop glue. It specializes each site for the two borrow outcomes and the
two hook discriminants. The hook itself is dynamic. The executor checks
the hook receiver and host identity and forwards the event name and
argument slice or result reference. The second site's input can hold either
a successful value or a host error. All paths and source origins are pinned.

[LifecycleProof.lean](LifecycleProof.lean) checks both generated programs
for arbitrary names, argument lists, returned results, states, flags,
error reporters and callbacks. The x.3 corollary specializes the name and
empty argument list. A present hook observes the incremented count. The
reply includes a positive count because the host guard is still held on
normal return. Drop subtracts from that count even when the hook returned
an error. The balanced corollary establishes restoration when the hook
preserved the count it observed. An absent hook restores the initial
counter and returns success. On a borrow conflict, the diagnostic reporter
receives the original count, Context/InternalError and the actual message.
Its error, flag and state are propagated.

The runner trusts Charon, the custom interpreter, valid references, primitive
Rc and cell operations, and dynamic callback and diagnostic effects supplied
by the caller. Debug values are represented by typed payloads. Normal paths
exclude panic unwinding. The corollary assumes the x.3 call-site operands,
which need their own correspondence proof. No complete import credit.
Controls reject an opaque borrow and detect a missing drop. Lean rejects
well-typed substitutions that omit release, erase the callback error, or
change the name on the return event.
