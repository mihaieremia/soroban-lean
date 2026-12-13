# First production certificate boundary

Frozen before implementation. Target soroban-env-host 30.0.1, Linux x86_64,
default host features, experiments/wasm/host30/host.lock. The env.json
context import x.3 get_ledger_sequence has no guest arguments and returns a
U32Val. In host.rs 1266 it reads sequence_number via with_ledger_info.
The alternative x.8 get_max_live_until_ledger at 1316 shares the borrow and
encoding but also calls max_live_until_ledger and has deadline arithmetic
and overflow error paths. Existing deadline extraction reduces only that
extra work. Start with x.3.

## Required universal claim

For every corresponding reachable live VM and host state at entry to the
registered x.3 dispatch callback, compare the pinned implementation with
Lean through callback return or trap, including any rollback performed at
this boundary. Cover every supported protocol and all initial budgets,
fuel balances, ledger values, diagnostic settings and borrow outcomes.
Excluding a state requires a proved reachability invariant. No assumed
successful calls, sufficient resources, initialized ledger or empty queues.
Initialization of the surrounding VM and the guest program before and
after this invocation are outside the callback. Show that registration
and callback identity match the pinned import.

Compare exact returned ABI bits or error/trap classification and payload,
ledger, storage, object tables, authorization, frames and borrow restoration,
events and diagnostics, budget and tracker state, fuel transfer and retained
charges, and every other caller-observable effect including failure paths.
Establish the frame rule for untouched state. Explicitly identify what
the callback delegates to outer transaction rollback and prove preservation
of the state required there. Preserve the pre/post representation relation.

## Evidence required for credit

Pin original sources, generated macro bodies, dependency graph, toolchain,
MIR, translation, model and theorem types. Document all trusted assumptions.
An assumed implementation-specific operation, opaque reachable body, hand
model without refinement, unresolved branch, unsupported axiom, or missing
observation keeps the import open. Track body, core, state, dispatch/ABI,
metering, errors and rollback separately. Require one composed Lean theorem,
standard axiom audit, clean independent offline replay and negative controls
for stale inputs, weaker statements and missing duties. Only count unique
registered imports with that evidence. No family expansion of credit.
