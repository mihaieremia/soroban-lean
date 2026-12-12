# From project import to independent release qualification

Base `b8d10ec` on main. The [ledger](ledger.json) and [original gates](backlog.json) remain authoritative. Start by running `python3 scripts/compat/ledger.py`. Preserve the 18 accepted tasks, every reviewed statement lock and all earlier measurements. Keep new evidence by revision and wheel digest.

The product target is one offline project intake and one repeatable check after review. Every package and ABI entry must have a disposition. Unknown inventory, unsupported semantics and missing approval stay visible. A new project's business intent still requires independent confirmation.

## Parallel delivery

Use one integrator and three workers with exclusive write ownership. Keep changes isolated from the default checkout. Start the first three lanes together. The integrator runs the distribution lane while they work. Start protocol work on existing fixtures and integrate it after the first two lanes agree on the interface.

| Lane | Ownership and work | Acceptance |
|---|---|---|
| 1. Project onboarding | Project and scan modules. Resolve workspace membership, features, lockfiles, dependencies and generated roots. Generate usable paths and classify blockers with recovery steps. | Run the installed wheel outside the repo on renamed, non-example single and multi-package projects. Repeat after a revision. Preserve prior outputs, count failed packages and verify original files are untouched. |
| 2. Specification drafts | Planning and goals modules. Derive typed, attributed draft rules from unambiguous ABI and effect evidence. Include success witnesses, explicit errors, observed state, initialization and preservation. | Demonstrate arithmetic, read-back and stateful rules. Ambiguous shapes remain questions. No automatic approval. Check altered binder, ignored result, impossible premise and omitted transition controls. |
| 3. Compiled semantics | Optional Wasm modules and certificate tests. Extend a reachable instruction or host effect required by a pinned consumer. Bind bytes, host assumptions, resource domain and output. | Recheck both pinned exports and a new positive case with Lean. Reject changed bytes, missing host bindings and unsupported reachable behavior. Keep production runtime fidelity separate. |
| 4. Protocol verification | Suite and external consumer fixtures. Link caller, callee and shared state with explicit proof obligations for initialization, success, failure and rollback. | Require checked links to both roots and the shared boundary for composed source credit. Retain the model and sampled results separately. Replay the three external cases and one owner-supplied property. |
| 5. Distribution and CI | Integrator owns CLI registration, schemas, packaging, workflows, docs and evidence records. Provide a pinned installation and reusable consumer check. | Reproduce the wheel twice. Test fresh installation, migration, JSON consumers, offline rerun and missing-cache diagnostics. Validate portable and full platform coverage separately. No publication or deployment. |

## Close the six gates

| Gate | Required evidence before acceptance |
|---|---|
| E2 | Independent decisions on Increment, Capped and Governor requirements, adaptations, witnesses, assumptions and observed Wasm. Keep all three in the denominator. |
| E3 | After E2, a separate reviewer replays the pinned inputs and compares actual proofs and observations. Obtain a dated maintainer decision and replay for a frozen partner requirement. |
| F4 | After E2, independently review Increment export semantics, storage, TTL, failure and resource assumptions. Recheck the exact module. |
| G1 | Rebuild and recheck both bundles on a separately provisioned computer. Compare goals, review inputs, types, artifacts and assumptions. Retain both run IDs and cache diagnostics. |
| G2 | After E3 and G1, verify the hosted release matrix on the candidate revision. Distinguish portable macOS checks from full extractor coverage. Record all exclusions. |
| G3 | After G2, independently replay the exact fee export certificate on a fresh machine. Check the trusted components, input domain and negative controls. |

## Measurement and handoff

Record per project the selected revision, SDK, platform, wheel digest, commands, elapsed time, manual edits and decisions, custom adapter size, ABI denominator, translations, approved requirements, checked properties and independent reproductions. Compare against the same pinned inputs. Report the 193-endpoint translation series separately from the three-property panel. Keep open obligations and failed runs. No worker may approve its own changes.

Use the [qualification checklist](QUALIFICATION.md), [review procedure](REVIEW.md), [offline replay](../tutorials/offline-bundle.md) and [external comparison](../../benchmarks/recheck/README.md). Mark a gate accepted only when its required evidence exists. If a reviewer, machine or toolchain is unavailable, prepare the exact replay packet and continue other ready work.

## Implementation entry points

- [Workspace intake](../../cli/README.md#bring-your-own-contract) reports package counts, feature selections, dependencies and recovery steps.
- [Typed drafts](../../cli/srbl_core/drafts.py) keep inferred requirements separate from user goals. [Scalar checks](../tutorials/consumer.md) link a supported user-selected rule to a fresh extraction.
- [Authorization and event semantics](../../experiments/wasm/announce/README.md) cover one optimized export.
- [Protocol decisions](../../examples/two-contract/linked/README.md) link two decision functions and the transactional model. Host correspondence remains open.
- [Pinned installation and CI](../tutorials/consumer.md#repeat-in-ci) reproduce the check from a wheel with an independently supplied digest.
