# Evidence contract

[Goals v1](../../schemas/goals.schema.json) is attributed authoring input. The [examples](../../examples/verification) express requirements independently of the executable manifest. Reject duplicate JSON keys, repeated IDs, package or ABI mismatches and preservation keys differing from the endpoint set. A changed requirement needs a new review. Never migrate or regenerate a reviewed lock in place.

A check emits one srbl-result-v2 object on stdout with status, exit_code, claims, diagnostics and next_action. Progress goes to stderr. Resolve the report against the run directory. Keep verify, suite, their reports and exit codes at v1. A v1 pass alone leaves the scope of any new request undecided.

Each claim names the package, property ID, endpoints, requested scopes, actual evidence by scope, assumptions, review status and missing obligation IDs. Qualify IDs by package and property. Use implementation, signature, initialization, preservation/ENDPOINT, witness and whole_export_correspondence for their respective obligations. Keep source identity, manifest and generated hashes, exact artifact digest, tool versions, stage logs and lock hashes in the referenced v1 report and evidence. Keep the separately elaborated signature and reviewer disposition distinct. Report changes to implementation, toolchain and environment as review inputs.

Only a fresh checker produces verdicts. A proof scope requires proved_under_assumptions. Only tests and bounded replay accept passed. An absent scope is open. Unsupported shapes stay unsupported. A proof of the negation can establish refuted. Failed tactics and timeouts leave a proof open. Never promote a helper or a sampled case to a universal proposition.

| Priority | Exit | Status | Meaning |
|---|---|---|---|
| 1 | 2 | error | Invalid input or tooling error |
| 2 | 4 | changed | Reviewed input differs |
| 3 | 1 | failed | Conclusive failure |
| 4 | 3 | incomplete | Missing evidence or required review |
| 5 | 0 | satisfied | Every requested obligation met |

The demonstration may ask for technical checks alone. Release policy additionally requires independent review. An unsigned review packet has no approval authority.
