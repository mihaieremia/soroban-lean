# SRBL and Soroban Lean engineering handoff

Copy this document into a new engineering session in the soroban-lean repository. The implementation baseline is commit `2472bdb730095b7d5a644f6009b1dcf1fae93622`. Check the current checkout before relying on any baseline number. This prompt describes future work. It grants no permission to publish, transmit code, deploy contracts or change locked evidence.

## Mission

You are responsible for making SRBL a reproducible source-level verification workflow for Soroban Rust contracts. A developer should be able to give it a workspace and an optional design document or formal specification. It should discover contracts, translate their implementations, resolve SDK and host dependencies, propose and check requirements, generate Lean theorems, prove what follows, independently replay the proofs and show exactly what remains unresolved. It should explain a failed property in terms of return values, state and source locations. Start from the existing CLI and reusable Lean libraries.

The primary acceptance command is

```sh
srbl repo --workspace ./contract --spec invariants.json --strict
```

Design the no-spec workflow so that inferred intent is visibly provisional. Never turn a description of the current implementation into the user's desired invariant by default. Keep the offline path available. A provider may assist with drafting and proof search under the active authorization. The kernel, frozen statements, independently reconstructed evidence and explicit assumptions determine the verdict.

## Read first and establish the baseline

1. Inspect git status, HEAD, project instructions, toolchain pins and lockfiles. Preserve unrelated work, original receipts, frozen goals and negative controls. Check the actual installed CLI help before proposing flags. Keep development runs in fresh directories.
2. Read `docs/verification/SDK_STORAGE.md`, `docs/verification/SEMANTIC_INVENTORY.md`, `docs/verification/NEXT.md`, `experiments/universal/BOUNDARY.md`, `experiments/universal/README.md` and the replay documentation. Inspect `SorobanLean.lean`, the SDK and Host namespaces, `cli/srbl_core`, `experiments/strict` and the qualification scripts. Resolve conflicts using current code, pinned inputs and independently replayed results.
3. Identify the exact SDK, host, target, features, Cargo dependency graph, compiler, Charon, Aeneas, Lean and Wasm identities. The documented inventory uses SDK 30.0.0 and host 30.0.1. It groups 96 permitted feature selections into 40 native and 20 Wasm configurations. Its independent host build differs from the default-feature production certificate target. Keep those denominators separate.
4. Establish a clean consumer baseline with a built wheel and a fresh trusted synthetic contract outside the source tree. Record the command, exit code, generated evidence and all missing dependencies. Cargo builds and Lean elaboration execute code. Use isolated trusted inputs. Keep network and provider use out of qualification replay.
5. Produce a machine-readable progress table for every gate below. Give the independently derived denominator, completed identities, unsupported identities, assumptions, evidence paths, replay date and next blocker. Mark unavailable evidence unknown. Avoid a combined percentage based on unrelated counts.

## What was completed and what the evidence means

Treat the following as scoped achievements. There is no demonstrated 100% SDK, host or arbitrary contract guarantee.

| Delivered capability | Evidence and scope |
| --- | --- |
| SDK and host inventory tooling | Configuration enumeration, ABI locations, call dependencies and a 200-import host catalog exist. A name match or model binding establishes inventory coverage only. |
| Generated codecs and component checks | ABI and macro-derived types, selected primitive and nested codecs, guest words, optional records, key conversions and selected SDK implementation dictionaries have replay paths. Some refinements require lower-layer assumptions. |
| Rust storage projections | Selected structured LLBC bodies yield ordered writes, forwarded helper arguments, Boolean paths, enum keys, record constructors, map lookups, typed returns and TTL operations. Compiler projections are narrower than arbitrary Rust translation. |
| Transaction model | Typed success, failure, readback, rollback, untouched slots, repeated keys, finite histories, result-dependent scripts and selected dispatch cases have Lean laws. Registry dispatch checks installed artifact identity under stated hypotheses. |
| Invariant workflow | JSON record predicates, arithmetic, input-specific obligations, preservation, initialization and checked snapshot boundaries are generated for supported writers. Removal can leave a required-present predicate open. |
| Assurance infrastructure | Content-addressed proof candidates, dependency invalidation, isolated replay, strict inspection, reporting and open obligations exist. Cached strategies require fresh verification. |

### Recorded regression results at this baseline

- The constructed single-record fixture replayed 52 claims across deposit, position and reset. The strengthened arithmetic specification also replayed 52 claims for those same endpoints. Do not add them as unique coverage. Tightening the arithmetic bounds by one leaves the affected writer open.
- The computed fixture replayed 54 claims in isolated trees, with 7 for deposit, 41 for position and 6 for reset. It covers widening a u64 and a u32 to i128, multiplying, storing the record and reading it under the model. The checked operation succeeds throughout that domain. A u64 by u64 control that may overflow i128 is rejected. Addition and subtraction had local generated Lean checks on modified compiler inputs. Only the multiplication case in this fixture used the actual Rust build.
- The six-endpoint keyed fixture replayed 60 conditional claims. A matching removal prevents automatic preservation of a required-present record. An older strict receipt became stale after a shared SDK file changed. Regenerate fresh end-to-end CLI evidence before relying on the current strict verdict.
- Ten Lean boundary examples covered the inclusive deadline, expiration, changed content, changed identity, lost access, monotonic sequence and multiple receipts. The checker works on supplied restored snapshots. It does not authenticate a ledger or execute archival.
- Eighteen focused Python tests passed on the last arithmetic change. This is not a full release qualification. Local output directories are disposable and may be absent from another checkout.
- The documented production correspondence baseline is **0/200 universal certificates**. The first target is x.3. Current host model laws, reference samples, extracted component bodies and partial proofs cannot increase this count.

### Recreate selected evidence

Use an already primed checkout with the pinned tools. Choose new output paths for every run. Do not overwrite or silently repin previous evidence.

```sh
git status -sb
git rev-parse HEAD
lake build SorobanLean.SDK.CheckedRecord SorobanLean.SDK.SnapshotRead
lake env lean tests/host/SnapshotRead.lean
work=$(mktemp -d)
python3 -B experiments/strict/check_projections.py "$work/computed-run" --only computed
python3 -B experiments/strict/check_projections.py "$work/constructed-run" --only constructed --arithmetic
python3 -B experiments/strict/check_projections.py "$work/keyed-run" --only keyed
SRBL_COMPUTED_RUN="$work/computed-run/computed" \
SRBL_CONSTRUCTED_RUN="$work/constructed-run/constructed" \
SRBL_KEYED_RUN="$work/keyed-run/keyed" \
PYTHONPATH=cli python3 -B -m unittest test_computed_storage test_constructed_storage test_record_values test_keyed_storage
```

Confirm that the capture-dependent tests ran without skips. The fixture harness is a component test. Separately run the installed CLI, strict inspection and offline replay. See the inventory document for the feature matrix and the universal README for required host build inputs. If prerequisites are missing, report the exact missing artifact and keep independent work moving.

## Highest priority integration milestone

Take one fresh synthetic registry through the complete public CLI. Use typed enum keys, a map of structured rows, a separately stored supply value and an independently defined external observation. Implement initialization, insertion, replacement, removal, lookup and a multi-write update through local helpers. Include a non-unit return and a possible failure after the first write. Freeze expected behavior before proof search.

1. Reconcile exported ABI, macro expansion, Rust implementation, LLBC body, translated Lean definition and caller-visible result for each method. Record every transformation and its justification. Pin the exact Wasm artifact and distinguish a digest match from semantic equivalence.
2. Extract each read, write, deletion, TTL action and child invocation in execution order. Preserve key identity after encoding, not just Rust variable names. Relate each operation to the relevant host action and generated codec. Carry the returned value or trap through the proof.
3. Derive the map total independently from decoded surviving entries. Relate it to the separate supply field and to the chosen independent observation under explicit external-contract assumptions. A repeated key replaces its previous entry. Quantify over equal and different keys. Include all intermediate values and final committed state.
4. Prove initialization from absent state, success preservation, failure rollback, untouched-key frames and composition over arbitrary finite histories. Include a witness of a successful state-changing call. Exercise a failed update followed by a successful read and another write.
5. Show that changing a return, field binding, order, call target, deadline, source, dependency or input bound invalidates the appropriate conclusion. Record which theorem failed or which evidence became stale. Preserve the original specification throughout.
6. Deliver one report that links each endpoint and path to source spans, typed effects, frozen theorem, proof status, assumptions, replay receipt and any validated discrepancy. A user must be able to distinguish an unsupported translation from a failed property.

## Parallel workstreams

When parallel work is authorized, give each team disjoint file ownership and a common versioned evidence format. Assign a separate reviewer to reconstruct the expected inventory and replay the integrated result. Do not allow the same generator to silently define both the expected denominator and the successful subset.

### 1. Inventory, conversion semantics and generated bindings

Start in `sdk_inventory.py`, `codec_generator.py`, `codec_correspondence.py`, `trait_correspondence.py`, `type_compiler.py` and the extraction experiments. Enumerate public SDK declarations, methods, macros, blanket implementations, trait selections, feature gates and target differences. Match actual compiler-selected bodies to declarations and record ambiguity explicitly.

For every supported primitive and composite type, prove the encoding and decoding relation in both directions, key injectivity, canonical ordering where necessary, exact conversion errors and validity of guest handles. Cover small and object-backed numbers, signedness, strings, symbols, addresses, bytes, fixed-length bytes, time values, options, results, tuples, vectors, maps, structs, enums, errors and nested aliases. Track recursive type limits and unsupported generics. Require precise rejection of malformed tags, lengths, fields, ordering and out-of-range values. Derive codec requirements from reachable methods and selected SDK implementations. Match contracttype, contractimpl, contracterror, contractclient and contractevent expansion where applicable.

### 2. Source translation and effect extraction

Inspect `source_resolution.py`, `storage_transition.py`, `storage_operations.py`, `record_values.py`, `transition_report.py` and the translation bridge. Reconcile inventory from workspace crates, modules, reexports, generated methods, trait implementations and ABI exports. Resolve transitive helpers, monomorphization, mutable references, shared borrows, aliasing, closures, loops, pattern matches, early returns, errors and unwinding. Expand beyond bounded Boolean paths with explicit control-flow coverage and loop invariants.

Preserve Rust numeric widths, signed operations, casts, checked, wrapping and saturating behavior. A potentially overflowing operation needs a separate failure transition and proof before it can enter the verified path. Lift arithmetic from output record constructors to loaded values and helper results. Compare translated function evaluation with model actions through a checked refinement proof. Do not delete opaque calls, replace unknown effects with identity, or infer success from a return signature.

### 3. Collections, structured storage and TTL

Reuse `SorobanLean/SDK` collection and typed storage laws. Cover construction, lookup, replacement, removal, iteration, indexing, ranges, comparisons, update closures and failure behavior for maps, vectors and bytes. Include malformed values, object-backed representations, ordering and duplicate-key semantics. Prove read-after-write and frame theorems at the encoded key and value level.

Cover instance, temporary and persistent storage for every supported operation, including update and try-update, TTL renewal, expiration, archival and restoration. Model the instance dirty map, flush and enclosing transaction rollback. Include authorization, events and resources in the relevant state relation. Prove laws for explicit ledger advancement and distinguish data deadlines from instance and code lifetimes. Extend the snapshot checker to concrete authenticated receipts only with evidence for their origin.

### 4. Transaction histories, external dispatch and accounting

Start from `KeyedHistory.lean`, `KeyedInterleave.lean`, `InstalledHistory.lean`, `InstalledInvariant.lean`, `SnapshotRead.lean`, `SupplyLedger.lean` and `EndpointHistory.lean`. Generalize to heterogeneous endpoint arguments, typed responses, nested calls, callbacks, authorization trees, events, failures, recovery, upgrades and changing contexts. Bind selected callees to actual implementations or named specifications. Report unsupported external effects. Prove frame preservation, return propagation and rollback at each nesting level, including failures recovered by the caller.

Keep cumulative balances, stored book values and independent external observations separate. Prove protocol-wide invariants from actual entrypoint transitions. Generate explicit initialization, success, failure, read-only, frame, reachability and induction obligations. Include all relevant endpoint types. Do not infer preserved accounting from a projection defined as the same expression on both sides.

### 5. Production host correspondence

Keep this lane running independently of source-level progress. Read the frozen x.3 boundary and compare progress with x.8. Build the first full certificate for get_ledger_sequence before applying a family generator. Inspect production extraction, callback registration, reachable states, state and borrow relations, ABI conversion, guest words, object handles, metering, fuel, failures, traps, diagnostics, rollback and observable post-state.

Quantify over every admissible input and corresponding initial state. Prove any excluded state unreachable. Successful reference samples, matching names, assumed successful dispatch, modeled dependencies and sufficient-budget assumptions cannot establish universal correspondence. Record the trusted computing base and unverified compiler or extraction steps explicitly.

```sh
work=$(mktemp -d)
rc=0
python3 -B experiments/universal/run.py --out "$work/x3" || rc=$?
case "$rc" in 0|3) ;; *) exit "$rc" ;; esac
python3 -B experiments/universal/test_run.py "$work/x3"
python3 -B experiments/universal/replay/test_check.py
```

Read summary.md, report.json and replay/report.json. Exit 3 means open production obligations. Count only independently accepted import identities. After the first certificate, automate shared duties for ledger getters, numeric conversions, collections, storage, TTL, lifecycle, authorization, cross-contract calls and specialized cryptography. Verify every import-specific difference. Keep the catalog of 200 fixed for this pin and regenerate the denominator when upgrading.

### 6. Agent guidance and autonomous proof engineering

Shipped: a versioned security skill library in `cli/srbl_core/skills/` (`srbl-skills-v1`), packaged in the wheel and resolved offline by `cli/srbl_core/skill_library.py`. `srbl skills list`, `srbl skills show NAME` and `srbl skills select --stage S --packet FILE` inspect it. It replaces the eight workflow skills proposed earlier: discovery, translation, storage tracing, replay and reporting are deterministic CLI stages, not provider guidance. What providers lacked was skepticism, so every skill is about finding defects.

`core.md` is always loaded: state the intended rules from names, types and docs before reading a body, enumerate hypotheses per argument and per external call, compare, then report a concrete counterexample. Describing a defect and answering `matched` is a contradiction. Locked requirements and frozen statements are never edited. Eleven class skills follow the same layout (Checks, Theorem shapes, Counterexample hypotheses, Output) and cite the existing Lean library:

| Skill | Class |
| --- | --- |
| `rounding` | conversions round against the user; BPS/WAD/RAY floor, ceil, half-up (`RoundingSigned.lean`) |
| `authorization` | `require_auth` on the debited address; spender versus `from`; allowance paths |
| `privileged-access` | owner, role and pause guards (`OzGuards.lean`, `OpenZeppelin/*`); re-initialization |
| `money-flow` | where value enters and leaves; stored accounting tracks custody (`Custody.lean`, `CustodySac.lean`) |
| `entrypoint-arguments` | negative, zero, aliased, unregistered token, overflow-edge arguments |
| `arithmetic` | overflow paths, decimal scaling, division by zero, multiply-before-divide (`Int256Specs.lean`) |
| `external-calls` | repeated calls in one transaction, callbacks, stale reads across calls |
| `storage` | expected writes, lost updates, key aliasing, frames (`storage_reconciliation`, `storage_frame`) |
| `return-values` | returns match the state change and the documented meaning |
| `approvals` | approvals the contract grants are bounded and revoked or consumed |
| `received-amounts` | credit the measured balance delta; fee-on-transfer and rebasing tokens |

Every provider request goes through `Router` (`cli/srbl_core/routing.py`). It loads `core` plus up to seven class skills whose `stages` include the request stage and whose `triggers` occur in the outgoing packet (the stage instruction excluded), ranked by saturating trigger hits. Selection is deterministic. `--skills auto|off|all` and repeatable `--skill NAME` on the hybrid commands control it. The journal identity binds the library digest, so a response drafted under one library never replays under another. Each journal event records the loaded skills and the SHA-256 of the rendered skill text, and the eval receipts copy both. `propose`, `plan`, `prove` and `assist` prepend skills to their free-form prompts and record the same manifest. Skills never change a response format or the acceptance procedure: an assistant still cannot approve its own proof by changing the acceptance procedure, and a revised requirement still receives a new identity and independent review.

Open: a skill evaluation per class beyond the five public twin pairs in `cli/evals/cases`, and settlement of provider intent so a skill-guided intent can refute in Lean rather than only flag.

### 7. CLI evidence, diagnostics and release qualification

Make the workflow resumable by dependency identity. Hash source, lockfiles, feature flags, generated artifacts, dependency bodies, toolchains, skill versions, specifications, Lean definitions and theorem statements. Invalidate transitively and recheck every reused theorem on the current subject. A strategy cache is a search accelerator. Keep proof evidence bound to the exact subject.

For every endpoint and invariant, expose the source span, resolved call chain, inputs, named assumptions, covered branches, ordered state changes, return value, failed action, rolled-back effects and proof identity. Give machine-readable JSON, readable Markdown and CI results. Treat a time limit, unproved goal, failed translation, incompatible cache, unsupported import and a confirmed counterexample as distinct statuses. A failed proof alone establishes no contract defect. Restrict demonstration traces to owned synthetic examples and validate each claimed discrepancy against its frozen property.

Run independent offline replay in clean trees. Audit all accepted roots and their transitive axioms. Include controls for modified statements, hidden dependencies, stale reports, wrong Wasm, different ABI, omitted endpoints, unavailable providers, changed helper bodies and missing cost events. Test with the installed wheel outside the checkout. Preserve earlier evidence and issue a new receipt for each new subject.

## Definition of done

Require evidence for each row individually. Report source-level progress separately from universal production correspondence.

| Gate | Target |
| --- | --- |
| Pinned SDK symbols across supported configurations | 100% inventoried |
| Host import identities | 200/200 inventoried for the current pin |
| Supported conversion implementations | 100% accounted for |
| Supported type codecs and round-trip proofs | 100% generated and checked |
| Supported SDK operations | 100% connected to reusable semantics |
| Storage operations | 100% with explicit failure behavior |
| Reachable dependencies | 100% with a disposition |
| Unreported opaque calls, assumptions or unjustified translations | 0 |
| Accepted proofs with sorry or unapproved axioms | 0 |
| Accepted proofs independently replayable | 100% |
| Missing mandatory invariant obligations | 0 |
| Production host import correspondence | 200/200 independently accepted universal certificates |

Version the supported configuration and operation inventory independently of the proof generator. Unsupported entries stay visible when calculating coverage. A disposition of unsupported is useful inventory evidence and leaves the affected verification obligation open.

At every milestone, report the exact commit, changed components, fresh commands, measured results, number of unique endpoints, differences from the previous receipt, assumptions, failed controls and the next concrete blocker. Finish with one reproducible source-to-report example and a release matrix linking every gate to its evidence. Claim full completion only when every required row has been independently verified.
