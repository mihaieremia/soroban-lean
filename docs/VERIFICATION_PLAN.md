# Soroban Lean execution plan

Baseline `7a4cc40` · [execution record and remaining proof obligations](RELEASE.md)

## Decision and scope

Make the shortest supported path from an existing Soroban project to a reviewed, repeatable theorem the organizing principle of the repository. Keep one public Lean library, one optional Rust extraction bridge and one local CLI. Preserve every demonstrated capability. Reduce the number of ways to do the same job before adding new machinery.

The first release goal is a complete workflow for explicitly supported contracts. The longer-term goal is a machine-checked chain from a specified Soroban execution environment and a particular compiled artifact to a reviewed property. Treat those as separate milestones. Some Rust features, SDK operations and host behavior will remain unsupported at first. Report them individually. Never turn partial translation, selected tests or bounded replay into a universal claim.

**First milestone demo.** From a clean checkout of a small Rust contract, one developer runs inventory, generates a plan, approves the intended requirement, reviews bindings, and checks a theorem. On the next revision, CI regenerates the definitions and checks the same reviewed claim without an AI account. Repeat on a stateful example with a successful execution witness and a failure case.

## Minimal design

| Component | Owns | Dependency rule |
|---|---|---|
| SorobanLean | Host state transitions, SDK codecs, domain models, proofs and axiom auditing | Remains usable without Aeneas, Mathlib, a provider or a Rust build |
| SorobanLean.OpenZeppelin | Reusable library-specific definitions and proofs | Optional direct imports for consumers. Keep the aggregate import for compatibility |
| aeneas-bridge | Rust stand-ins, generated-code conventions, external interpretations, effect and refinement lemmas | Depends on specific core modules. Ordinary storage proofs should import zero OpenZeppelin modules |
| srbl | Discovery, reproducible execution, evidence, optional planning and proof assistance | One executable. One implementation per stage. Preserve distinct project and suite semantics |
| Consumer repository | Requirements, configuration, approved bindings, generated references, proofs, locks and Wasm regressions | Verification works offline with dependencies cached. No provider required for CI |

Keep the current two Lake workspaces and the Rust workspace. Preserve both Lean umbrella imports. Avoid new services, a second theorem language, a custom solver, a provider daemon or a second source of manifest truth. Use small Python modules behind the existing CLI. Keep raw tool output as evidence. Share stage execution and artifact handling without forcing scan, verify and suite into identical policies.

### Rules for reducing code

1. Establish a capability inventory before changing behavior. Each row has an ID, owning file, public names or command, consumer, regression check, baseline result and proposed disposition. Track model-only capabilities even when no example imports them.
2. Use four dispositions. Keep, consolidate, isolate behind an optional import, or retire with a demonstrated replacement. No removal solely because a declaration is large, rarely referenced internally or generated.
3. Preserve public Lean names and elaborated types, including instances, notation and tactic behavior used by clients. Compare exported declarations under the same Lean version and recompile consumer fixtures. Preserve public Rust signatures and feature combinations. Keep aliases or forwarding imports where needed.
4. Maintain CLI command names, flags, exit statuses, manifest v1, report v1, proof naming, generated paths and current lock interpretation. Compare normalized output with old readers. Introduce a versioned opt-in format for incompatible additions. Never rewrite a consumer's reviewed lock automatically.
5. Every consolidation records old and new production lines, duplicate paths removed, touched public interfaces, test results and clean/incremental build times. Report new functionality and test growth separately. Reject a reduction that sacrifices a theorem, witness, failure check or supported input.
6. Prefer deleting a redundant orchestration path to compressing proof terms. The baseline review found about 1.74% exact ten-line repetition in compared source. A blanket line-cut quota would reward the wrong work.

## Evidence contract

Track the following facts independently for each property. A project-level summary must retain the denominator of discovered endpoints, failed packages and all open obligations.

| Fact | Required evidence |
|---|---|
| Discovered | Package, revision, compiled Wasm digest and ABI endpoint |
| Translated | Rust source location, extraction mode and generated Lean symbol, with opaque calls and overrides listed |
| Modeled | External operations mapped to named definitions, model versions, assumptions and unresolved behavior |
| Specified | Requirement source, quantified inputs, preconditions, intended success and failure behavior, affected state and approved type |
| Proved | Lean-checked theorem, approved axiom dependencies, type lock, relationship to the intended computation and feasibility evidence where relevant |
| Tested | Exact artifact and test names, observed cases and results |
| Replayed | Pinned artifact, runtime and case bounds, trusted components and outstanding obligations |
| Artifact correspondence proved | A checked refinement or equivalence theorem linking the relevant artifact semantics to the property under stated assumptions |

Use existing JSON reports as the starting point. Add a separate, versioned review artifact only where v1 cannot express a fact. Keep the human summary derived from the same data. The aggregate result must say which claim passed. A missing build is unknown coverage. An opaque operation can be discharged by an explicit interpretation with its remaining assumptions visible. A name match or dependency reference alone cannot establish semantic correspondence.

## Parallel execution protocol

Use **24 work packets**, each small enough for a separate owner. Run at most four concurrently in the current environment, including the coordinator if active. With one coordinating agent, dispatch up to three workers at a time. On a larger host the dependency graph allows more concurrent workers. The overall ceiling is 50 agents, including reviewers. There is no reason to allocate all 50. Reuse agents across waves.

The coordinator owns integration, shared interfaces, umbrella imports, packaging, version changes and workflow files. Workers own the narrow scopes below. A named owner is a role, not a requirement for a new permanent agent. Use isolated branches or worktrees for simultaneous edits. Keep build outputs isolated and share only immutable dependency caches. Queue heavy Lean and Rust builds according to available memory.

**Dispatch template**

> Take packet ID from this plan against the latest integrated baseline. Read its prerequisites and baseline inventory. Work only in the assigned scope. Add or port the regression check before removing an old path. Preserve public names, locked statements and recorded assumptions. Return the patch, commands and results, evidence of parity, size and timing deltas, unresolved items and rollback instructions. Do not edit shared files without the coordinator or approve your own changed specification.

### Scheduling and write ownership

| Ready together | Exclusive writes | Integration point |
|---|---|---|
| 01–04 | Separate baseline fixture directories, no production changes | Coordinator assembles the inventory and freezes Gate A |
| 05–08 | Bridge Lean imports, CLI runner, vault example and Rust shims respectively | Coordinator checks imports and regenerated output together |
| 09–11 | Initializer module and templates, example scripts and test fixtures, CLI decomposition respectively | 11 first publishes module stubs and owns srbl.py. 09 and 10 submit registration changes through 11 |
| 13–15, 17, 19–21 | Evidence module, arithmetic fixtures, storage fixtures, agent module, reference fixtures, suite fixture and OpenZeppelin fixture respectively | Coordinator owns schema changes and schedules edits to shared Lean definitions sequentially |
| 16, 22 | Planner and compiled correspondence package respectively, once each packet's prerequisites pass | Coordinator wires the command and updates packaging |
| 18, 23, 24 | Independent consumer runs, benchmark and release in dependency order | Coordinator signs off each gate with the relevant evidence |

Each packet yields one reviewable change. Run the package checks on the integrated revision before advancing any dependent packet. Revert a failed change independently. Do not stack a cleanup, a changed theorem and a changed binding in one patch.

### Wave 0 · Make today's behavior reproducible

All four packets are independent. Do not refactor until the coordinator has integrated their artifacts.

| ID | Owner and scope | Required result |
|---|---|---|
| 01 | Lean compatibility | Snapshot public declarations and imports for both libraries, audited axiom sets, tactic fixtures, key instances and cold/warm times. Establish the baseline with both umbrella builds |
| 02 | CLI compatibility | Capture ten commands, wheel installation, JSON and error fixtures, generated layouts, all provider adapters, coverage, statement locks, scan, suite and compiled replay behavior |
| 03 | Consumer compatibility | Run eight standalone examples, two verified contracts, scaffold templates and supplied mutation evaluations. Map each property to its theorem and assumption set. Inventory external lending requirements separately |
| 04 | Rust and model coverage | Inventory five bridge crates, macro and feature surfaces, SDK and OpenZeppelin versions, stand-in checks, external bindings, local overrides and opaque calls. Identify which claims have only fixture evidence |

**Gate A.** Commit a compact machine-readable inventory plus reproduction commands. Keep large logs as CI artifacts. Record pre-existing failures explicitly. An unavailable external pilot remains unverified until rerun. No silent baseline changes.

### Wave 1 · Remove duplication and unnecessary dependencies

After A, start 05, 06 and 07. Start 08 when a worker frees up. The coordinator first freezes the Python module boundary and keeps the existing entry point operational.

| ID | Owner and scope | Required result |
|---|---|---|
| 05 | Lean import graph | Narrow Types, HostBridge, Patterns and Tactics imports. Preserve umbrella audits. Demonstrate a storage consumer with zero transitive OpenZeppelin imports and measure rebuild cost |
| 06 | CLI execution | Extract shared command runner, stage logs, digests and evidence writing from cli/srbl.py. Preserve timeouts, scratch isolation, failure statuses and mode-specific freshness checks. Own this file exclusively until handoff |
| 07 | Canonical models | Compare the local vault example and library definitions, including Nat versus Int domains. Add a direct library consumer and prove the relevant relation before replacing any local model. Retain the teaching example if it demonstrates a distinct abstraction |
| 08 | Rust shims | Consolidate repeated SDK declarations only where generated Rust interfaces and Charon output remain equivalent. Leave explicit stand-ins when abstraction changes extraction. Add feature-matrix and stand-in checks |
| 09 | Project setup, after 06 | Move minimal, token and vault template behavior behind one initializer. Preserve the legacy generator as a forwarding command and verify every existing template still builds |
| 10 | Example runners, after 06 | Move audit-crate checks and storage all-features tests to canonical checks. Convert both example run scripts into thin wrappers, preserving invocation paths and meaningful failure behavior |
| 11 | CLI boundaries, after 06 | Separate manifests, inventory/extraction, Lean checking and optional providers from argument parsing. Preserve one console script and the wheel. Coordinate 09 and 10 through frozen module interfaces |
| 12 | Documentation and CI, after 09–11 | Replace stale current-state claims with reproducible figures. Preserve the historical audit with revision scope. Consolidate common CI setup, keep installed-wheel and library checks, and run scaffold tests |

**Gate B.** All A checks pass. No unapproved public API or statement changes. One initializer implementation, one canonical verification path per mode, thin compatibility wrappers, and no new runtime service. Compare production size against A before adding product features. If the result grows, explain each increase and remove unnecessary abstraction.

### Wave 2 · Turn translation into reviewed properties

After B, the coordinator freezes an editable plan format and example fixtures. Start 13, 14 and 15 together. Packet 16 owns the planner command and consumes those outputs. Packet 17 can work from the same fixtures.

| ID | Owner and scope | Required result |
|---|---|---|
| 13 | Provenance and reporting | Link endpoints, generated roots, bindings, named helpers and theorem types. Diff model bodies, assumptions, toolchain and dependency revisions separately from type locks. Surface unresolved or ambiguous links for review |
| 14 | Arithmetic templates | Add a checked capped-fee equality example alongside conservation. Cover explicit range, rounding and failure semantics. Demonstrate reuse on a second calculation with a different signature |
| 15 | Stateful templates | Package one-key read-after-write, isolation, rollback, event and authorization properties. Include a success witness, initialization, per-call preservation and finite-trace induction. Demonstrate a second key with distinct interpretation |
| 16 | Planner, after 13–15 | Add proposed srbl plan. Produce an editable backlog from scan output, requirements and supported templates. Show inferred versus documented requirements, missing decisions, model obligations and candidate theorem signatures. Never overwrite an existing manifest or lock |
| 17 | Agent workflow | Separate statement drafting from proof repair. Support offline drafts, local candidates and the existing provider choices. Generate reviewable templates and bounded retries. For first-time proofs, review the proposed signature before proof search and compare the checked result to that signature before creating the final lock. Current statements requires a compiling proof. Keep statement, model and assumptions fixed during repair. Preserve failed attempts and unresolved goals |
| 18 | Independent consumer acceptance, after 16–17 | Onboard fresh pure and stateful repositories using published instructions. Verify a second revision without a provider. Record manual edits, time to first theorem, review time and unsupported steps |

**Gate C.** Two clean consumer runs, including a second revision, pass without undocumented setup. A changed requirement, changed binding or missing witness is visible to reviewers. Existing verify remains compatible. New strict review mode requires explicit disposition of unmapped endpoints and open obligations. A draft can never mark itself approved.

### Wave 3 · Broaden supported Soroban behavior

After B, 19–21 may proceed independently of Wave 2 using separate fixtures. Integrate their evidence with 13 before release.

| ID | Owner and scope | Required result |
|---|---|---|
| 19 | Host and SDK correspondence | Publish a versioned operation matrix for storage and TTL, authorization, accounts and assets, events, rollback, collections, codecs, numeric operations, cryptography and deployment behavior. Add reference comparisons and scoped refinement lemmas. Mark budget, metering and protocol limitations explicitly |
| 20 | Multi-contract proofs | Add a self-contained two-contract suite with an actual cross-call, state reconciliation, success witness and failed-call behavior. Preserve the three-contract lending manifest and run it when its pinned workspace is available |
| 21 | OpenZeppelin integration | Build a source-linked consumer of actual shared token or vault models, with explicit rounding and accounting hypotheses. Inventory coverage for the remaining modules. Separate model proofs from correspondence to the upstream release |
| 22 | Compiled evidence, after 13 and 19 | Preserve pinned bounded replay. Specify the exact Wasm subset, decoder, execution and host semantics, observable effects and trust assumptions. Prove a first end-to-end correspondence result for one pure compiled endpoint or publish the precise open proof obligations |
| 23 | Independent benchmark, after 18–21 | Reproduce versioned package runs, record failures and denominators, separate translation from reviewed proof coverage, compare cold/warm costs, and retain representative reports. Re-run the four supplied evaluations and verify their Lean witnesses |
| 24 | Release and migration, after 22–23 | Build a candidate wheel and prepare pinned compatibility matrix, migration notes, CI example, evidence samples and support matrix. Verify installation in a separate clean environment. Review unsupported claims before tagging any release |

**Gate D.** Release only the supported scope. A workflow release may ship with explicitly open artifact correspondence. A claim of end-to-end formal verification requires a checked correspondence chain for the named artifact and environment. If packet 22 remains open, keep that claim out of release materials.

## What remains beyond the first release

1. Extend the compiled correspondence proof from one pure function to stateful calls, ABI encoding, host effects, failure and rollback. Specify resource limits and protocol revisions. Reuse an existing formal semantics where its scope and assumptions fit.
2. Extend to cross-contract execution, environment assumptions and trace invariants. Require explicit models for external contracts and supported context changes.
3. Maintain an unsupported-feature queue derived from reproducible consumer cases. Add a new library abstraction only after identifying a consumer and a regression fixture.
4. Recheck the supported matrix on Lean, Rust, Aeneas, SDK, OpenZeppelin and protocol upgrades. Keep earlier pinned configurations reproducible where supported.

## Verification checklist

Run these baseline commands from the repository root with the documented pinned tools. Use the existing installed-wheel workflow for clean-room installation and artifact retention.

```bash
python3 scripts/test_public.py
python3 -m unittest discover -s cli -v
python3 scaffold/test_scaffold.py
python3 aeneas-bridge/scripts/test_check_standins.py
cargo check --manifest-path aeneas-bridge/rust/Cargo.toml
(cd aeneas-bridge && lake build)
SRBL_E2E=1 SRBL_BIN="$(command -v srbl)" python3 -m unittest discover -s cli -v
srbl verify --manifest examples/fee-split/srbl.json --require-coverage
srbl verify --manifest examples/storage-contract/srbl.json --require-coverage
```

Record skipped checks separately. Keep live provider calls optional and use approved public fixtures. The baseline review observed 22 installed CLI tests passing with one authenticated-provider test skipped. Test counts may grow. Preserve the individual behaviors. The baseline included 12,352 core and 1,888 bridge declarations audited. Those are diagnostic counts, not targets for proof quality.

### Release scorecard

| Measure | Acceptance criterion |
|---|---|
| Existing capabilities | Every baseline row passes or has an explicitly approved equivalent. No unexplained loss |
| Proof integrity | No new admitted proofs or custom axioms in audited claims. No unreviewed changes to types, bindings or assumptions |
| Minimality | One owner per stage, no duplicate initializer implementation, zero OpenZeppelin dependencies for the minimal bridge storage fixture |
| Usability | Clean pure and stateful onboarding, repeatable second-revision verification and explicit records of manual steps |
| Evidence | Each claim has an auditable scope. All unknowns, exclusions, failed packages and remaining assumptions are visible |
| Performance | Compare three matched cold and warm runs with A. Investigate median regressions above 10% before accepting them |
| Generality | Direct OpenZeppelin consumer, self-contained multi-contract suite and versioned external benchmark |
| Compiled correspondence | Report exactly which artifacts and behaviors have checked correspondence. Preserve bounded labels elsewhere |

## First dispatch

The coordinator fixes the baseline revision and opens packets 01, 02 and 03 in parallel, then 04 at the first free slot. Integrate Gate A before any deletion. The first implementation batch is 05, 06 and 07. Put the first release candidate through Gate C before expanding the supported contract matrix.
