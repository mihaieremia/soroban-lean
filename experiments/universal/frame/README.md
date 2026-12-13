# x.3 frame evidence

The [callback boundary](../BOUNDARY.md) includes state left behind after
successful and failing calls. This evidence remains **conditional**.
It grants no complete import credit.

From the repository root, use new destinations and the same pinned offline
tools as the [getter composition](../refinement/README.md). Omit
`--replay` on the first command to build independent prerequisites.
The examples below reuse outputs from `experiments/universal/run.py`.

```sh
root=.srbl/universal-run
python3 -B experiments/universal/frame/check.py --out .srbl/x3-frame --replay "$root/replay"
python3 -B experiments/universal/frame/controls.py .srbl/x3-frame
python3 -B experiments/universal/frame/access.py --out .srbl/x3-access \
    --replay "$root/replay" --diagnostics "$root/diagnostics"
```

The first runner checks the dependency reports and hashes and recompiles
the pinned Lean sources, including the projected ledger borrow and getter
body. It does not import prerequisite oleans. The field layout comes from
the structured LLBC type for HostImpl. The controls require rejection of
ledger erasure, ignoring a return hook, and assigning storage and objects
to the same column.

## Which state is compared?

[FrameProof.lean](FrameProof.lean) factors the complete modeled dispatch
schedule at the two trace stages. `lastHook` covers every outcome, including
an immediate trap during entry, fuel return or charging. If the prefix
succeeds, the return trace stage runs even when the ledger read produces a
pending HostError. Its resulting state remains the comparison point if that
stage itself traps or if a later phase fails. A failed prefix instead uses
the state left by entry tracing. Neither trace stage is assumed pure.

`localFrame` constructs the frame obligations for all other phases using
explicit adapters. Those adapters see the complete state and return a result
and writable columns. The body uses the checked borrow schedule and both
diagnostic cases. The writable partition includes host budget and tracker
state, events, disable_tracing and VM fuel. Changes to these columns need
their own correspondence proofs. The identity augmentation and pure
validation and marshalling steps use the x.3 model.

[Inventory.lean](Inventory.lean) accounts for all 14 HostImpl fields.
`fields` preserves the full ledger, its borrow counter, objects, storage,
context stack, authorization, other protected cells, caller data and outer
rollback state relative to the last executed trace stage. Each protected
column can have a different type. `stableField` recovers the generic
`FrameDuties` for one observation when both trace stages preserve it.
`stable` specializes this to absolute equality of the entire protected
snapshot under the corresponding hook assumption.

## Production evidence and limits

The default-feature 30.0.1 implementation takes a trace hook through
`e2e_invoke.rs` and installs it at line 520. The host passes a shared
Host to the hook at `host.rs:4047`. Interior mutability is possible through
that reference, including `set_ledger_info` at line 567. A proof for all
hooks cannot infer that the ledger at read time equals the initial ledger.

[access.py](access.py) independently verifies the normalized LLBC digests
for state, diagnostics and the trace gate. It resolves direct projections
by HostImpl type identity, field index, local variable and consuming call.
The scan counts sites across those three normal-flow graphs. The direct
mutable borrows are the events buffer and the two attempts to write
disable_tracing. The other direct sites borrow ledger, diagnostic_level
and disable_tracing for reading. [AccessProof.lean](AccessProof.lean)
checks the sites and the behavior of the two debug-mode assignments.
In the enabled branch a successful final borrow clears the flag even if
the initial value was true. A failed final borrow leaves the shadow result.
The scan also checks that a shadow-mode call occurs between the two
assignment sites in the pinned traversal. Borrow success and control-flow
selection are parameters in this segment.

The direct scan does not establish a transitive write set. Calls through
other helpers or aliases, native references, tracing code, metering,
shadow execution, VM access, memory allocation and unwinding are outside
that scan. Native correspondence still requires proving adapter effects,
including restoration of temporary borrows, agreement on mutable columns
and actual callback scheduling. Outer transaction rollback is not
performed by this frame theorem.
