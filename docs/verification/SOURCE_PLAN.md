# Source verification delivery plan

Benchmark against [Lusterna](https://github.com/Certora/lusterna) on workflow capabilities.
Keep production host equivalence and compiled Wasm proofs as separate goals.
Use local synthetic fixtures and the pinned offline toolchain. Preserve historical
locks and ledger decisions.

| Workstream | Acceptance test |
|---|---|
| Workspace driver | Start from Cargo, inventory every package and ABI endpoint, retain failures, never overwrite input proofs |
| Extraction | Resolve a dispatcher to a unique body, isolate its native dependency closure, match source spans, refuse opaque dependencies |
| Inference | Derive a property from unfamiliar names and accept explicit independent requirements. Distinguish inferred behavior from intended behavior |
| Specification checks | Reject known vacuous shapes, check elaborated types against separate signatures, require the generated root |
| Proof development | Run bounded attempts with feedback, check Lean axioms and types, keep unsuccessful attempts and evidence |
| Stateful verification | Generate storage adapters and track their assumptions separately from native extraction |
| Runtime | Test guest values, memory, ordering, point encodings, rollback and cost models against pinned semantics |
| Wasm | Check additional restricted instruction fragments against synthetic compiled artifacts |
| Release | Rebuild the wheel, test installed CLI and replay a fresh report. Retain all endpoints in the denominator |

A successful example only establishes its stated property in the identified model.
Do not infer benchmark parity, host fidelity, approval of business intent or
independent-machine reproduction from local tests.

See the [hybrid verification plan](HYBRID_PLAN.md) for the next implementation milestones and comparative evaluation.
