# x.3 caller path selection

The [caller evidence](../caller/README.md) records the possible caller-local
operations. This component selects one path from the same pinned production
callback using a Boolean observation at each branch site. Use a fresh output
path and the same offline tools. Omitting `--caller` rebuilds that component.

```sh
python3 -B experiments/universal/selection/check.py \
  --caller .srbl/x3-caller --out .srbl/x3-selection
```

[lower.py](lower.py) resolves Charon's deduplicated branch constants, follows
the ordinary edges of the callback, traces control-flow discriminants through
map_err and branch, and identifies the local supplying each residual. It checks
the pending result variant moved to local 0 after successful replenishment.
Identical suffixes share graph nodes. Drop-flag branches are joined only when
both arms have identical projected operations and return disposition.

[PathProof.lean](PathProof.lean) checks the selected caller-local path and exit
against [the specification](Selection.lean) for **every** assignment of branch
observations. The checks include the following.

* The callback constructs the wrapped caller exactly when the entry hook was
  skipped or succeeded, fuel return succeeded and dispatch charging succeeded.
* Lookup also requires a skipped or successful exit hook. A successful
  augmented result requires both validation and marshalling to pass. An
  augmented error instead reaches lookup after preparing a trap.
* The six early exits correspond exactly to failure before lookup. Lookup or
  refill failure supersedes a pending result, including a pending trap.
* Every selected caller-local path is in the caller census. A selected lookup
  retrieves the original caller under the same assumptions as the getter and
  caller components.

The runner rechecks the input pins, recompiles all Lean source dependencies
without importing old object files, and checks the theorem types. For a
negative control it reverses the Continue and Break targets of the budget
charge in the actual LLBC. This leaves both calls available in the graph.
The modified graph must compile, then Lean must reject the selection proof.

## Limits

The 127 syntactic paths include infeasible outcomes. The result is a
conditional control-flow proof. It abstracts the dependency outcomes, trusts
the specialized projection and inherits the caller token abstraction. It does
not prove the branch values supplied by the production VM, data payloads,
errors beyond their originating phase, lifetime or drop effects, unwinding,
rollback or the whole callback. No new import credit follows from it.

[Prefix.lean](Prefix.lean) supplies the entry, refund and charge guard
observations from the modeled execution. The caller is constructed exactly
when that prefix succeeds. On an earlier error the selected path has no
caller operations and the invocation returns the precise error with cleanup
applied to the failing state. This requires a disabled entry trace to succeed.
Later guards remain parameters.
