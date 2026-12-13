# Hybrid source verification plan

Proposed work from revision `cb11d7c`. This plan extends the [source plan](SOURCE_PLAN.md).
It does not change any release decision. The [matched run](../../benchmarks/source/README.md)
is a regression baseline of 13 positive cases and one false rule. It covers
arithmetic and control flow. It cannot establish general parity.

## Product goal

A developer supplies a trusted Cargo workspace, optionally with a design
document, JSON requirements or Lean propositions. One run inventories every
endpoint, attempts every requirement and explains what remains open. A CI
runner can replay accepted artifacts without a provider. The report separates
intent, proof, translation, host correspondence and compiled execution.

Keep the current offline default. A proposed hybrid mode on `srbl run` would
accept an explicit provider, permitted inputs, attempt count, time limit and
spend limit. No implicit fallback to another provider. For this project the
only approved external inputs are isolated synthetic benchmarks and their
specifications through the existing Claude Code subscription. Use recorded
responses for deterministic integration tests. No project upload is needed
to develop the orchestration.

## How a run should work

1. **Inventory.** Record package, build features, ABI, source spans, reachable
   functions, storage effects and host calls. Preserve unresolved entries.
2. **Collect requirements.** Run structured parsing, design grammar, ABI and
   effect analysis and code patterns concurrently. Preserve explicit locked
   goals. Code-derived behavior stays labeled as inferred. A disagreement
   with a locked goal creates a separate diagnostic and never replaces it.
3. **Fill gaps.** Ask AI to interpret unresolved clauses or propose additional
   invariants. Require a citation, typed terms, preconditions, success and
   failure behavior, affected keys and dependencies. Keep unsupported clauses
   visible. Independently review ambiguous intent before reporting alignment.
4. **Freeze the claim.** Type-check terms against the ABI. Check for empty
   domains, missing methods, weakened conditions and vacuity. Elaborate the
   proposition separately. Bind its hash to the extracted root, assumptions,
   toolchain, source and model versions. Keep multiple claims per endpoint.
5. **Solve.** Try deterministic templates, tactics and witness search first.
   For open goals, give an agent the frozen statement and bounded diagnostics.
   Permit helper lemmas and proof edits in a disposable project. A change to
   the statement or assumptions creates a new obligation. An agent cannot
   edit the checker, evidence, approved inputs or acceptance policy.
6. **Check and replay.** Rebuild in a clean directory, compare theorem types,
   audit axioms and check a negation for a formal refutation. Record unverified
   examples as leads. A separate reviewer compares the cited requirement
   with the proposition without seeing the author's rationale. Reviewer
   disagreement leaves intent open even when the theorem checks.
7. **Resume.** Record dependencies per obligation. Invalidate affected results
   when a dependency changes. Require incremental and clean runs to agree.
   Proof replay uses saved artifacts and never calls an agent.

## Five milestones with two workstreams each

| Priority | Workstream A | Workstream B | Exit test |
|---|---|---|---|
| 1. Shared obligations | Define a versioned requirement record and adapters for JSON, design, ABI, patterns and effects | Add bounded provider routing, session events and offline replay of recorded responses | One endpoint has two independent goals. An incorrect AI suggestion cannot overwrite either. A timeout preserves all remaining work. |
| 2. Broader specifications | Compile typed arithmetic, quantification over supported collections, old/new state, events and failures | Infer cited clauses from prose and independently check intent, coverage and satisfiability | Test unfamiliar terminology, conflicting requirements, omitted conditions and impossible domains. Every clause has a disposition. |
| 3. Autonomous repair | Classify build and translation failures and propose isolated adaptations | Develop helper lemmas from Lean diagnostics and replay solutions against frozen claims | Recover a build failure, an extraction failure and a proof failure. Reject a changed theorem, extra axiom and unverified source rewrite. |
| 4. Stateful Soroban proofs | Derive transitions from extracted calls, including keys parameterized by addresses, frames and nested invocations | Connect transitions to host semantics and compare against pinned Rust and compiled fixtures | Prove a two-account transfer conserves balances and unrelated keys, and check rollback on failed authorization and failed nested calls. Display unresolved links. |
| 5. Comparative qualification | Freeze unseen synthetic projects and independent expected outcomes before tuning | Reproduce matched runs, measure developer effort, compare clean and incremental evidence and publish scoped results | Every score traces to artifacts. Open, unsupported and interrupted cases remain in the denominator. |

Start milestones 1, 4 and the fixture design for 5 together. Milestones 2
and 3 can proceed in parallel once the obligation schema is fixed. Freeze
the held-out cases before exposing them to implementation teams.

## First implementation slice

Use [automatic.py](../../cli/srbl_core/automatic.py) and
[design.py](../../cli/srbl_core/design.py) as adapters into a new shared
obligation representation. Preserve the existing CLI and evidence readers.
Give each record a stable requirement ID, package and endpoint set, source
kind, citation, locked flag, typed predicate, domain, assumptions, dependencies
and separate intent, proof and correspondence statuses.

Connect [session.py](../../cli/srbl_core/session.py) and
[stages.py](../../cli/srbl_core/stages.py) to a bounded proposal queue using
[providers.py](../../cli/srbl_core/providers.py). Reuse
[judge.py](../../cli/srbl_core/judge.py) for structural screening and
[source_replay.py](../../cli/srbl_core/source_replay.py) for final checks.
Add a fake provider with response fixtures for successful drafting, malformed
output, refusal, conflicting requirements and exhausted budget.

The first merge should demonstrate a locked JSON rule, a recognized design
clause and an unfamiliar clause on the same contract. Check that offline
mode makes zero requests, hybrid mode routes only the unresolved clause,
and provider-free replay reproduces the checked statements. Mutate the
specification, an imported helper and a host binding separately. Require
each change to invalidate its dependent proofs. Preserve all 14 baseline
outcomes and the deliberately unsuccessful exit for the false rule.

## What counts as an advantage

| Capability | Measurement | Proposed acceptance rule |
|---|---|---|
| AI contribution | Compare offline, hybrid and Lusterna on identical eligible inputs | Hybrid solves additional independently specified goals with no loss of previously checked goals. |
| Specification fidelity | Compare formal claims with frozen expected domains, effects and failure cases | No credit for a weaker claim, an omitted condition or an unreviewed assumption. |
| Automated recovery | Track original source identity, elapsed time, retries, edits and external usage | A rewritten program earns original-source credit only with a checked correspondence argument. |
| Reproducibility | Compare fresh, resumed, incremental and provider-free replays | Identical checked statements, assumptions and verdicts on unchanged inputs. |
| Platform depth | Report source, modeled state, Rust differential, extracted refinement and compiled execution evidence per operation | Count each evidence class separately. A catalog entry or passing sample cannot earn universal equivalence credit. |

Proposed first held-out evaluation uses 12 new synthetic projects with at
least 60 requirements, including at least 15 deliberately false claims.
Include multi-crate changes, arithmetic, collections, unfamiliar prose,
persistent state, authorization, TTL and nested rollback. Keep the matched
Rust subset separate from platform-specific scenarios. Run three fresh
trials per configuration under declared budgets. Score inference quality
separately from solving supplied goals. Record missing results and report
counts, elapsed time, interventions, assumptions and provider usage.
Require zero invalid proof credits and successful local replay of every
credited proof or refutation before making a comparative claim. A finite
sample cannot establish correctness for all contracts.

## Implementation and evidence

- The [hybrid tutorial](../tutorials/hybrid.md) covers the CLI, provider
  limits, mixed obligations, model checks, continuation and replay.
- [Typed JSON rules](../tutorials/typed_rule.md) and
  [proof repair](../tutorials/proof_repair.md) document supported terms and
  tactics. [Build recovery](../tutorials/build_repair.md) explains the
  source-preserving recovery policy.
- [Transfer checks](../../tests/transfer/README.md) connect an extracted
  transfer method to a decoded host frame under explicit assumptions.
- The [qualification runner](../../benchmarks/qualification/README.md)
  measures source proof outcomes separately from finite Wasm observations
  and imported Lusterna reports.

The [developmental qualification results](../../benchmarks/qualification/RESULTS.md) record the initial three-trial comparison and its limits.
