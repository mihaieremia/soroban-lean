# Soroban-Lean Pipeline Review & Verification Architecture

This document presents the end-to-end architectural review, root-cause gap analysis, remediation design, cross-contract formal verification architecture, and trust-boundary audit for `soroban-lean`.

> **Privacy & Generality Invariant:** Every translation pass, effect extractor, argument-validation check, cross-contract verifier, Lean proof obligation, and native replay harness in `soroban-lean` is protocol-agnostic and derived uniformly from Rust/Cargo -> Charon LLBC -> Aeneas `Funs.lean`. Public documentation, unit tests, and evaluation suites reference only public synthetic fixtures (`math-vault`, `arg-guard-vault`, `cross-vault`, etc.) and public reference workspaces (`blend-contracts-v2`, `rs-lending-xlm`, `zenex-contracts`); private SDK 20.5 evaluation corpora are referenced abstractly as `<private-sdk20-repo>`.

---

## 1. Executive Summary & End-to-End Architecture

`soroban-lean` verifies Soroban Rust smart contracts across three cooperating layers:

1. **Lean 4 Host, SDK & OpenZeppelin Semantics (`SorobanLean/`):**
   Models protocol-30 host ledger state (`SorobanLean.Host.LedgerState`, `SorobanLean.Host.Dispatch`), typed SDK collections and codecs (`SorobanLean.SDK.StorageCodecs`, `SorobanLean.SDK.TypedStorage`, `SorobanLean.SDK.CrossContract`), OpenZeppelin Soroban primitives (`SorobanLean.OpenZeppelin.{Ownable,AccessControl,Pausable,RoleTransfer,FungibleToken,Math}`), and the metaprogramming axiom gate (`SorobanLean.ProofAudit`).
2. **Aeneas Rust Shims & Lean Bridge (`aeneas-bridge/`):**
   - *Rust Extraction Shims (`aeneas-bridge/rust/`):* Closure-free `#![no_std]` stand-ins (`soroban-sdk-aeneas-shim`, `soroban-sdk-aeneas-macros`, `stellar-macros-aeneas-shim`, `stellar-oz-aeneas-shim`, `soroban-host-trait`, and `fixed-point-math-1.3.0`) enabling Charon + Aeneas to compile and extract real Soroban contracts without closure-heavy runtime machinery.
   - *Lean Bridge (`aeneas-bridge/SorobanLeanAeneas/`):* Connects Aeneas-generated `Result`/scalar/256-bit terms to `SorobanLean` via `HostBridge.lean`, `CrossContract.lean`, `FixedPointMathSpecs.lean`, `DraftBridge.lean`, `ConcreteWitness.lean`, `SdkModels.lean`, `Rounding.lean`, `RoundingSigned.lean`, `Custody.lean`, `CustodySac.lean`, `SacConservation.lean`, `OzGuards.lean`, and `Audit.lean`.
3. **Python CLI & Verification Orchestrator (`cli/srbl.py`, `cli/srbl_core/`, `cli/evals/`):**
   Drives workspace discovery, Wasm ABI inspection, bounded build/translation recovery, symbolic LLBC effect extraction, endpoint argument-validation auditing, cross-contract graph & compositional proof generation, Lean 4 theorem verification, native `soroban-sdk` `testutils` counterexample replay, AI-assisted drafting/tactic search (`claude`/`codex`), and reproducible reporting.

### End-to-End Verification Pipeline

```text
  Rust / Cargo Workspace (SDK 20.x–30.x, Cargo.lock)
          │
          ▼  (project.py, build_repair.py, contract_imports.py, sdk_versions.py)
  Target Detection & Wasm ABI Inspection
   ├─ wasm32-unknown-unknown (SDK <= 22) / wasm32v1-none (SDK >= 23)
   └─ contractimport! sibling Wasm prebuild + SHA-256 pinning
          │
          ▼  (scan.py, macro_keys.py, source_resolution.py, cross_contract.py)
  Charon LLBC Extraction & Generic Lowering
   ├─ Extraction-only audit manifest + per-crate shims (cross-contract)
   ├─ Monotonic recovery: macro_keys -> fn_item_eta -> diverging_calls -> llbc_lower
   └─ Optional --start-from dispatcher isolation
          │
          ▼  (aeneas -backend lean, -namespace, -subdir, -split-files)
  Aeneas Lean 4 Generation (`TypesExternal_Template`, `Types`, `FunsExternal_Template`, `Funs`)
          │
          ├─────────────────────────────────────────────────────────────┐
          ▼  (llbc_effects.py, funs_claims.py, arg_validation.py)       ▼  (aeneas_module.py)
  Uniform LLBC IR (`srbl-llbc-effects-v2`)                    Parametric `SDK` Elaboration
   ├─ Storages, events, auths, asserts/panics, math, rounding  ├─ axiom T : Type  -> inductive T
   ├─ Parameter validation flow (`pre_auth`/`pre_effect`/`late`)├─ axiom op ...   -> class <Ns>SDK
   └─ Cross-contract graph (`srbl-cross-contract-graph-v1`)    └─ Zero `axiom` declarations
          │                                                             │
          └──────────────────────────┬──────────────────────────────────┘
                                     ▼
  Lean 4 Proof / Refutation Verification (`#audit_local_soroban_theorem`, `#assert_module_standard_axioms`)
   ├─ Accounting math & rounding (`llbc_accounting.py`, `FixedPointMathSpecs.lean`)
   ├─ Storage/keyed reconciliation (`map_drafts.py`, `keyed_drafts.py`, `draft_bridge.py`)
   ├─ Execution-order argument guards (`arg_validation.py`)
   └─ Compositional cross-contract theorems (`cross_contract_proofs.py`, `CrossContract.lean`)
          │
          ▼  (witness_replay.py, cross_contract_proofs.py::run_multi_contract_replay)
  Native Soroban `testutils` Confirmation (isolated temp copy, `--offline`, `RUSTC_WRAPPER=""`)
   └─ Refutations promoted to `refuted_confirmed` ONLY on native execution confirmation
          │
          ▼  (repository_report.py, routing.py, freeform_proof.py)
  Unified Reporting (`repository.json`, `repository.md`, `REPORT.md`, `junit.xml`) & AI Providers (`claude`, `codex`)
```

---

## 2. Exhaustive Module-by-Module Review & Root-Cause Gaps Identified (R1)

An exhaustive review of `cli/`, `aeneas-bridge/`, `SorobanLean/`, and `cli/evals/` against real multi-crate and multi-SDK workspaces (`blend-contracts-v2` at SDK `22.0.7`, `rs-lending-xlm` at SDK `28.0.0` / `stellar-macros 0.8.0`, `zenex-contracts` at SDK `26.1.1` / `stellar-macros 0.7.2`, and `<private-sdk20-repo>` at SDK `20.5.0`) uncovered the following concrete architectural and implementation gaps.

### 2.1 CLI Entrypoint, Workflow, Orchestration, Providers & Routing

| Component | Original Role | Root-Cause Gaps Identified |
|---|---|---|
| `cli/srbl.py` | Top-level argparse dispatcher (`repo`, `run`, `suite`, `verify`, `check`, `pipeline`, `scan`, `replay`, `prove-reviewed`, `prove-open`, `report`, `doctor`, `init`, `host`, `skills`). | Lacked first-class pipeline reporting stages for **endpoint signature argument validation** and **automated workspace cross-contract verification** (cross-contract checks existed only for manual manifest-based `suite`). |
| `cli/srbl_core/workflow.py` | Command router for `repo`, `run`, `replay`, `prove-reviewed`, `prove-open`, `report`. | `prove-reviewed` delegated to `reviewed_workflow.execute`, which was coupled to hardcoded `_REVIEWED`/`_CASES` tables; `report --require-accounting` did not account for unvalidated argument findings or cross-contract failures. |
| `cli/srbl_core/open_proofs.py` | Experimental free-form provider proving over frozen claims (`srbl-open-proofs-v1`). | Consumed legacy `reviewed.json` projections tied to hardcoded tables rather than uniform `aeneas_module.py`-backed frozen claims over `Funs.lean`. |
| `cli/srbl_core/hybrid.py` | Orchestrates `srbl repo`: `_scan` -> `_draft` -> `repository.collect` -> `automatic.automatic` -> `_finish`. | Invoked `_draft` before LLBC accounting/argument validation converged, lacked automated cross-contract graph linking across discovered crates, and ran `llbc_accounting`/`map_drafts` without binding their results to `Funs.lean`. |
| `cli/srbl_core/routing.py` | Serialized, locked LLM queue for `offline`, `recorded`, `claude`, and `codex` (pinning `CODEX_MODEL = "gpt-5.6-sol"` and `CODEX_CONFIG = ("daybreak=true",)`). | Agent prompt packets omitted extracted parameter-validation matrices and cross-contract call-edge tables. |
| `cli/srbl_core/providers.py` | Lightweight draft provider adapter (`claude`, `codex`, `agy`, `grok`, `grok-cli`). | Invoked `codex` and `claude` outside `routing.py` without uniform schema diagnostics or alignment with `Funs.lean` context slicing. |
| `cli/srbl_core/freeform_proof.py` | Free-form tactic search (`screen`, `render`, `excerpt`, `search`) with statement hash verification. | `render`/`excerpt` could not elaborate raw `FunsExternal_Template.lean` + `Funs.lean` without importing global `axiom`s, blocking free-form proofs on arbitrary contracts. |
| `cli/srbl_core/skill_library.py` & `skills/*.md` | Deterministic skill matcher (`LIMIT=7`, `SATURATION=3`) across 16 security skills. | `skills/lean-proof.md` and `skills/lean-statements.md` linked to deleted protocol-specific proof modules (`blend_proofs.py`); security skills predated `aeneas_module.py`, `arg_validation.py`, `cross_contract.py`, and multi-type `FixedPointMathSpecs.lean`. |

### 2.2 LLBC Extraction, Lowering, Effects, Accounting & Proof Binding

| Component | Original Role | Root-Cause Gaps Identified |
|---|---|---|
| `cli/srbl_core/llbc_effects.py` | Symbolic LLBC path & effect extractor (`MAX_PATHS=32`, `MAX_STATES=1024`, `MAX_DEPTH=16`, `MAX_STEPS=80_000`, `MAX_ENDPOINT_SECONDS=2.0`). | Emitted lowercase IR terms (`{"arg":...}`, `{"const":...}`, `{"field":...,"of":...}`, `{"ctor":...,"fields":...}`, `{"op":...,"args":...}`) and path guards (`{"term":...,"equals":...}` / `"not_in"`), **incompatible** with `funs_claims.py`. Also lacked per-parameter pre-mutation validation flow (`param_flow`) and execution-order classification relative to `first_effect_pc`. |
| `cli/srbl_core/llbc_paths.py` | Explicit CFG construction (`build_cfg`), loop summarization (`summarize_loop`), `Switch`/`Try::branch` rollback, outcome classification. | Did not uniformly track nested `try_invoke_contract` `Result<Result<T, ConversionError>, Result<E, InvokeError>>` error-swallowing patterns or support `srbl-llbc-effects-v2` parameter flow hooks. |
| `cli/srbl_core/llbc_lower.py` | Pre-Aeneas LLBC passes: `devirtualize_fnptr`, `rewrite_global_reads`, `lower_nested_loops`. | Worked cleanly generically, but `scan.py` did not compose it monotonically with `macro_keys`, `fn_item_eta`, and `diverging_calls`, and `cross_contract.py` per-crate extraction needed the same fallback path. |
| `cli/srbl_core/llbc_accounting.py` | Rounding direction inference (`_FIXED_METHOD_RE`), field deltas, token transfers, `run_lean_batch`, `confirm_refutation_native`. | **(1)** `_EXTRACTED_SPECS` covered **only `i128`**, omitting `i64`, `u64`, `u128`, `i256`, `u256`; **(2)** `_rounding_spec` checked standalone `FixedPointMathSpecs` lemmas **disconnected from the contract's `Funs.lean`**; **(3)** `_extract_from_llbc` matched `"::storage::set_"` (missing `Persistent::set`/`Instance::set`/`Temporary::set`), passed empty effects to `infer_required_direction`, and triggered whenever *any* of `rounding_sites`/`delta_sites`/`transfer_sites` was empty; **(4)** `confirm_refutation_native` appended tests inline into `src/lib.rs`, omitted `--offline`/`RUSTC_WRAPPER=""`, and failed on multi-module or trait-impl contracts. |
| `cli/srbl_core/funs_claims.py` | Parses `Funs.lean`/`Types.lean` via `FunsIndex`, translates IR terms/guards to Lean propositions, verifies Lean batches. | **Fatal schema bug:** `term_to_lean` switched on PascalCase (`"Arg"`, `"Const"`, `"Ctor"`, `"Field"`, `"Read"`, `"Op"`, `"Unwrap"`) and `path_guard_to_lean` required `"holds"`, rejecting every `llbc_effects.py` lowercase IR record. Also could not elaborate Aeneas files with external `axiom`s without `aeneas_module.py`. |
| `cli/srbl_core/map_drafts.py` | Proves/refutes `storage_reconciliation` & `storage_frame` drafts over straight-line effects. | **Shadow-model gap:** Emitted a standalone `Int -> Option Int` Lean `def step` rather than proving properties over the contract's Aeneas-extracted `Funs.lean`, yet previously could grant `checked_under_model` credit without `Funs.lean` grounding. |
| `cli/srbl_core/{keyed_drafts,slot_drafts,draft_bridge,storage_binding,state_candidates,type_compiler,invariant_compiler}.py` | Auxiliary draft, bridge, and invariant compilers. | `keyed_drafts.py` defaulted to standalone `Int -> Int` `def step` models unless `draft_bridge.py` succeeded; `draft_bridge.py` lacked multi-type arithmetic unpackers (`I32`/`U32`/`I64`/`U64`/`U128`/`I256`/`U256`) and `checked_mul`/`checked_div`; `slot_drafts.py` compiled isolated `State` structs (`slot_model.py`). |
| `cli/srbl_core/{compiled_claim,bundle}.py` | Experimental Wasm transfer (`compiled_claim.py`) and offline bundle verification (`bundle.py`). | Intentionally scoped to static regression/tutorial inputs (`experiments/wasm/`); left untouched as fixed reference baselines. |

### 2.3 Replay, Workspace Discovery, Macro & SDK Version Handling

| Component | Original Role | Root-Cause Gaps Identified |
|---|---|---|
| `cli/srbl_core/witness_replay.py` | Generates & runs native `soroban-sdk` `testutils` replay tests for counterexamples. | **(1)** `_contract_type` only matched `impl Contract {`, failing on `impl Trait for Contract {` or multi-file `mod` trees; **(2)** `_initializer` recognized only `init`/`initialize`/`__constructor`; **(3)** rejected rich ABI types beyond `Address`/`i/u{32,64,128}` (`Vec`, `Map`, `Bytes`, `BytesN`, `Symbol`, `String`, `Option`, `#[contracttype]` structs/enums); **(4)** lacked multi-contract registration (`Caller` + `Callee` / `MockMaliciousCallee`) and consistent `--offline` + `RUSTC_WRAPPER=""` isolation. |
| `cli/srbl_core/project.py` | Cargo metadata, `cargo tree`, feature selection, `shim_cargo_file`. | **(1)** Hardcoded `wasm32v1-none/release` & `--target wasm32v1-none`, breaking SDK 20.5 (`<private-sdk20-repo>`) and SDK 22.0.7 (`blend-contracts-v2`) which build `wasm32-unknown-unknown`; **(2)** `shim_cargo_file` required **exactly one** unconditional `soroban-sdk` dependency, failing on real crates with `common`, `interfaces/*`, `soroban-fixed-point-math`, `stellar-*` OZ crates, or feature-gated `cvlr*` verification dependencies. |
| `cli/srbl_core/build_repair.py` | Bounded build/prebuild recovery on workspace copies. | `_prebuild` regex only matched `target/wasm32v1-none/release/...wasm`, missing `target/wasm32-unknown-unknown/{release,optimized}/...wasm` (`contractimport!` in `blend-contracts-v2`). |
| `cli/srbl_core/macro_keys.py` | Rewrites `soroban-sdk-macros` `const KEYS: [&'static str; ...]` -> `let KEYS: [&str; ...]` so Aeneas avoids global lifetime errors (`InterpStatements.ml:616`). | Hardcoded closed version table `{"20.5.0", "22.0.7", "28.0.0"}`, failing on `26.1.1` (`zenex-contracts`) and any other SDK `20.x–28.x+` release. |
| `cli/srbl_core/source_resolution.py` | Resolves ABI methods to Rust source bodies and expands `stellar-macros` guards. | Hardcoded `_GUARD_VERSIONS = {"0.8.0"}`, rejecting `0.7.2` (`zenex-contracts`), and supported only 3 of the 8 OZ guards (`only_owner`, `when_not_paused`, `when_paused`), omitting `only_admin`, `only_role`, `has_role`, `only_any_role`, `has_any_role`, and `#[contractimpl(contracttrait)]`. |
| `cli/srbl_core/{scan,contract_imports,sdk_versions,suite}.py` | Multi-stage scan, `contractimport!` prebuild, SDK selection, and cross-contract `suite`. | `scan.py` did not compose `fn_item_eta` and `macro_keys` together; `contract_imports.py` rebuilt `.wasm` inputs without linking callee crates into a workspace cross-contract graph; `suite.py` `composition_links` assumed `caller` and `callee` lived in the **same Rust crate** with a shared wrapper function, unable to verify `Client::new` / `invoke_contract` / `try_invoke_contract` across distinct workspace crates. |

### 2.4 Protocol Hygiene & Anti-Special-Casing Violations (R1, R5)

The audit identified direct violations of R1 (no per-contract hand fixes or shadow models) and R5 (strict privacy):

1. **Hardcoded protocol-specific modules & test suites:** Five `blend_*` modules (`blend_{bridge,calls,codec,helpers,proofs}.py`) and five private-protocol modules (`<private>_{bridge,calls,codec,helpers,proofs}.py`), plus 10 matching unit test files in `cli/tests/`.
2. **Hardcoded package/endpoint/hash dispatch tables:** `_REVIEWED`, `_CASES`, `_FILES`, `_CALLS`, `_BOUNDARY`, and `_PINS` tables across `reviewed_extensions.py`, `reviewed_coverage.py`, `reviewed_workflow.py`, `reviewed_claims.py`, `functional_specs.py`, and `functional_review.py`.
3. **Private leaks & leftover scratch state:** Private Wasm/source references in `cli/tests/test_contract_imports.py` and [Translation assumptions](TRANSLATION_ASSUMPTIONS.md), plus a `.srbl/` scratch directory in the workspace root.

### 2.5 Aeneas Rust Shims & Lean 4 Libraries

| Component | Original Role | Root-Cause Gaps Identified |
|---|---|---|
| `aeneas-bridge/rust/soroban-sdk-aeneas-macros/src/lib.rs` | Proc-macro stand-in (`contracttype`, `contracterror`, `contract`, `contractimpl`, `contractmeta`, `contractclient`, `contracttrait`, `contractevent`). | **(1)** Missing `contractimport!` macro (`blend-contracts-v2` could not compile against shim); **(2)** `contractimpl` ignored `_attr` and `contracttrait` was a no-op, dropping all default methods on `#[contractimpl(contracttrait)] impl Trait for Contract {}` (`zenex-contracts`); **(3)** `contractevent` only handled non-generic `struct`s, missing SDK 23+ `enum` and generic events. |
| `aeneas-bridge/rust/stellar-oz-aeneas-shim/{Cargo.toml,src/lib.rs}` | `#![no_std]` OpenZeppelin stand-in (`0.8.0`). | `Cargo.toml` pinned `soroban-sdk-aeneas-shim` directly—causing `Env` type mismatches and Lean namespace collisions during multi-crate extraction unless wrapped per crate—and lacked compatibility aliases for OZ `0.7.2` (`zenex-contracts`). |
| `aeneas-bridge/PER_CRATE_SHIM.md` | Prototype design for per-crate `soroban-sdk` wrapper manifests. | Not wired into `cli/`, and did not yet wrap `stellar-oz-aeneas-shim` or `fixed-point-math-1.3.0` per crate. |
| `aeneas-bridge/SorobanLeanAeneas/FixedPointMathSpecs.lean` | Rounding specs over `FixedPointMath/Funs.lean`. | Proved specs only for `i128` and `i256::mul_div_{floor,ceil}`; **zero specs** for `i64`, `u64`, `u128`, `u256`. |
| `aeneas-bridge/SorobanLeanAeneas/DraftBridge.lean` | `guard`, `key_guard`, `draft_bridge` tactic. | Unpacked `checked_add`/`checked_sub` only for `IScalar`/`UScalar`/`I128`, lacking `checked_mul`/`checked_div` and `I32`/`U32`/`I64`/`U64`/`U128`/`I256`/`U256` wrappers. |
| `SorobanLean/SDK/CrossContract.lean` | Models `strict`, `attempt`, `prepared_reentry`, `strict_preserves`, `attempt_preserves`. | Did not model scoped `authorize_as_current_contract` (`InvokerContractAuthEntry`) grants across `strict`/`attempt` invocations. |
| `aeneas-bridge/SorobanLeanAeneas/CrossContract.lean` | `EnvState` cross-call wrappers (`sacTransferOn`, `storageSetOn`, `withContractEnv`). | Lacked a formal lift (`liftDispatch`, `liftDispatchRecoverable`) connecting `SorobanLean.Host.Dispatch.Action` (`strict`/`attempt`) to Aeneas `Result (α × EnvState)` and `Funs.lean` definitions. |

---

## 3. Remediation Architecture (R2)

Every gap identified in R1 was fixed uniformly across the pipeline without per-contract special cases or shadow models.

### 3.1 Protocol Hygiene & Hardcoded Table Removal

- **Deleted** all 10 protocol-specific `*_bridge/calls/codec/helpers/proofs.py` modules (`blend_*` and the five private-protocol modules) and their 10 unit test files.
- **Replaced** hardcoded `_REVIEWED`, `_CASES`, `_FILES`, `_CALLS`, `_BOUNDARY`, and `_PINS` tables across `reviewed_workflow.py`, `reviewed_extensions.py`, `reviewed_coverage.py`, `reviewed_claims.py`, `reviewed_replay.py`, `functional_specs.py`, `functional_review.py`, and `open_proofs.py` with uniform derivation from `scan/report.json`, pinned `contract.llbc`, and `aeneas_module.py`-elaborated `Funs.lean` artifacts.
- **Cleaned** `docs/TRANSLATION_ASSUMPTIONS.md`, `cli/tests/test_contract_imports.py`, and `skills/*.md` links, and added `cli/tests/test_privacy_hygiene.py` as a standalone repository gate (Section 5.3).

### 3.2 Uniform Workspace Discovery, Multi-SDK Support & Rust Shims

- **Target Triple Auto-Detection (`project.py`, `build_repair.py`):**
  - `project.detect_wasm_target(metadata, sdk_version, package=...)` honors `.cargo/config.toml` `[build] target`, resolves `soroban-sdk` major version from `Cargo.lock`/`cargo metadata`, and selects `wasm32-unknown-unknown` for SDK `<= 22` and `wasm32v1-none` for SDK `>= 23`.
  - `_wasm_artifact` locates `<target_dir>/<triple>/{release,optimized}/<crate_ident>.wasm`.
  - `build_repair._prebuild` matches `target/(wasm32v1-none|wasm32-unknown-unknown)/(release|optimized)/...wasm` and routes builds with `RUSTC_WRAPPER=""`, `CARGO_NET_OFFLINE="true"`, and `stellar contract build` vs `cargo build --target ...`.
- **Multi-Dependency Audit Shim Setup (`project.py:shim_cargo_file`):**
  - Supports arbitrary multi-dependency workspace crates: rewrites `soroban-sdk` -> `soroban-sdk-aeneas-shim`, `stellar-macros` -> `stellar-macros-aeneas-shim`, `stellar-{access,contract-utils,tokens,governance}` -> `stellar-oz-aeneas-shim`, `soroban-fixed-point-math` -> `fixed-point-math-1.3.0`, preserves local workspace path dependencies, and strips optional `cvlr*` verification-only dependencies unless active in Cargo features.
- **Version-Agnostic Macros, Cache Integrity & Guards (`macro_keys.py`, `scan_cache.py`, `source_resolution.py`):**
  - `macro_keys.py` replaces the closed version set with `_major_version(version) >= 20` and `_targets_for`, rewriting `const KEYS: [&'static str; ...]` -> `#[allow(non_snake_case)] let KEYS: [&str; ...]` in `src/derive_struct.rs` and (for SDK 23+) `src/derive_event.rs` (guarded by `_KEYS_RE.search` so older `derive_event.rs` variants without `const KEYS` are skipped cleanly), pinned by content-addressed tree digests (`srbl-macro-keys.json`). `prepare` performs Cargo mirror-independent cache matching by excluding `record["source"]` from cache-hit equality while verifying per-file `original_sha256` against the active source checkout.
  - `scan_cache.py` (`srbl-scan-cache-v2`) hashes 11 scanner/config modules (`scan.py`, `project.py`, `macro_keys.py`, `source_resolution.py`, `contract_imports.py`, `diverging_calls.py`, `fn_item_eta.py`, `llbc_lower.py`, `extraction.py`, `sdk_versions.py`, `sdk_lines.json`) and all Rust shim sources (`soroban-sdk-aeneas-shim`, `soroban-sdk-aeneas-macros`, `stellar-macros-aeneas-shim`, `stellar-oz-aeneas-shim`, `fixed-point-math-1.3.0`, `soroban-host-trait`) into `package_key`, and pins a per-file SHA-256 `manifest` in `meta.json` that `restore` verifies before serving cached artifacts.
  - `source_resolution.py` accepts `stellar-macros` `>= 0.7.0` (`0.7.x` and `0.8.x+`), expands `_GUARDS` to all 8 OpenZeppelin guards (`only_owner`, `only_admin`, `only_role`, `has_role`, `only_any_role`, `has_any_role`, `when_not_paused`, `when_paused`), and tracks `#[contractimpl(contracttrait)]` trait defaults.
- **Rust Proc-Macro & OZ Shim Upgrades (`aeneas-bridge/rust/`):**
  - `soroban-sdk-aeneas-macros/src/lib.rs` implements a pure-Rust Wasm custom-section (`contractspecv0`) XDR decoder powering `contractimport!(file = "...")` (emitting `pub struct Client<'a>`, `impl<'a> Client<'a>` with `invoke_contract`/`try_invoke_contract`, and imported `#[contracttype]`/`#[contracterror]` structs/unions/enums with `Eq`/`PartialEq` derives); implements `contractmeta!`, `#[contracttrait]` + `contractimpl_trait_default_fns_not_overridden!` + `#[contractimpl(contracttrait)]` default-method expansion; and extends `#[contractevent]` to support `struct`, `enum`, and generic event items.
  - `soroban-sdk-aeneas-shim/src/lib.rs` provides `PartialEq`/`Eq` on core SDK types (`Error`, `ConversionError`, `InvokeError`, `I256`, `U256`, `Address`, `Symbol`, `String`, `Bytes`, `BytesN`, `Vec`, `Map`, `Timepoint`, `Duration`) and 1-argument `Address::from_string(&String)` (alongside `Address::from_string_bytes(&Env, &Bytes)`).
  - `stellar-oz-aeneas-shim/src/lib.rs` and `stellar-macros-aeneas-shim/src/lib.rs` maintain compatibility across OZ `0.7.2` and `0.8.0`.
- **Composable LLBC Lowering & Scan Retries (`scan.py`, `llbc_lower.py`, `diverging_calls.py`, `fn_item_eta.py`):**
  - `scan_extract` applies `diverging_calls.terminate`, and whenever unmodified Aeneas fails, invokes `llbc_lower.lower` (`devirtualize_fnptr`, which checks uniqueness `len(targets) == 1` per `(callee, arg_idx)` before specializing `FnDefToFnPtr` casts and replacing `FnPtr` types with `Unit`; `rewrite_global_reads`; and `lower_nested_loops`, which fails closed and restores the original body on nested `Continue(k > 0)`), re-terminates diverging calls, and retries Aeneas while pinning all rewrite/lowering provenance (`contract.rewrite.json`, `contract.lower.json`).

### 3.3 Unified LLBC Extraction & Scalable Path Coverage (`llbc_effects.py`, `llbc_paths.py`, `funs_claims.py`)

- `llbc_effects.py` and `llbc_paths.py` emit `srbl-llbc-effects-v2`, uniformly capturing:
  - `storages` (`Persistent`/`Instance`/`Temporary`/`Storage` and `Map` reads/writes/removals/`has`/TTLs with PCs),
  - `events` (`Env::events().publish` / `publish_event` / `#[contractevent]::publish`),
  - `authorizations` (`require_auth`, `require_auth_for_args`, OZ guards with origin & PC),
  - `asserts_panics`, `math_ops` & `rounding_sites` (all 6 numeric widths `i64`/`u64`/`i128`/`u128`/`i256`/`u256`),
  - `param_flow` (per-parameter checks, uses, and PCs), and `external_calls`.
- **Sub-LLBC Fallback & Scalable Symbolic Extraction (`llbc_effects.py`, `llbc_paths.py`):**
  - `llbc_effects._candidate_llbc_paths` falls back across per-endpoint and recovery sub-extractions (`dependency-endpoints/contract.llbc`, `endpoint-*/`, `body-*/`, `keys-*/`, `keys-dispatch-*/`, `codec-*/`, `eta-*`, `eta-keys-*`, `keys-eta-*`) whenever a base `contract.llbc` omits a body.
  - In `llbc_paths.py`, `build_cfg`, `summarize_loop`, `assert_states`, `enumerate_paths`, `_unwrap_fork`, `_try_switch_arms`, and `classify_outcome` handle CFG/loop/panic/result flow, while `llbc_effects.endpoint` excludes panic/abort arms (`classify_outcome == "panic"`) from returning-path budgets (`MAX_PATHS=256`, `MAX_STATES=8192`, `MAX_STEPS=80_000`) while still recording `panicking_paths` and panic `asserts`.
  - `llbc_paths._close`, `llbc_effects._freeze`, and `llbc_effects._merge_diamond` use bounded DAG/term budgets (`_term_size`, `_freeze` depth/node budgets) with scalar leaf preservation so branch-heavy functions merge pure diamonds without exponential term blowup.
  - Endpoints exceeding `MAX_PATHS` fall back cleanly to `llbc_effects._LinearExtractor` / `llbc_effects._cfg_summarize_endpoint` (`path_summarized=True`), and `llbc_effects.to_records` lowers opaque `"loop"` records cleanly to `Opaque(kind="call")` instead of failing extraction.
- `funs_claims.py` (`term_to_lean` and `path_guard_to_lean`) accepts both `llbc_effects.py`'s lowercase IR (`"arg"`, `"const"`, `"ctor"`, `"field"`+`"of"`, `"read"`, `"op"`+`"args"`, `"unwrap"`, `"discriminant"`, `"current_contract"`, `"call"`, and `"equals"`/`"not_in"`/`"in"`) and legacy PascalCase IR (`"Arg"`, `"Const"`, `"holds"`, etc.), and `FunsIndex.resolve_endpoint` handles impl-trait resolution (`.Insts.` / `{impl ...}`) and namespace-qualified parameter/return types (`_qualify_type`).

### 3.4 Execution-Order-Aware Argument Validation Audit (`cli/srbl_core/arg_validation.py`)

`arg_validation.py` (`srbl-arg-validation-v1`) runs automatically over every discovered ABI endpoint (`audit_endpoint` / `audit_package`):

1. **Execution-Order Classification:** Computes `first_effect_pc` (earliest PC of a storage write, external call, or token transfer) and `first_auth_pc`, partitioning parameter guards into `pre_auth`, `post_auth_pre_effect`, `post_effect_late`, or `missing`.
2. **Parameter Flow Checks Across ABI Types:**
   - *Signed & Unsigned Numerics (`i/u{32,64,128}`, `i/u256`):* `unvalidated_negative_or_zero_signed_amount`, `unvalidated_nonpositive_amount`, `zero_divisor_or_denominator`, `unbounded_bps_fee_slippage_window`, `lossy_narrowing_cast` (with concrete target-width witness values for `u32`/`i32`/`u64`/`i64`), and `unchecked_lossy_cast_or_overflow`.
   - *Addresses (`Address`):* `aliased_address_pair` (for unguarded pairs of `Address` parameters outside `__constructor`) and `self_or_zero_or_unauthed_address` (including self-address and unauthenticated authority sinks).
   - *Composites (`Vec`, `Map`, `Bytes`, `String`, `Option`, `#[contracttype]` UDTs):* `empty_or_unbounded_collection`, `invalid_enum_or_struct_invariant`.
   - *Ordering Defect:* `late_validation_after_effect` when any check executes after `first_effect_pc`.
3. **Direct `Funs.lean` Binding & Fail-Closed Confirmation:** `_lean_verify_param` invokes `_build_guard_rejection_spec` (unfolding `lean_fn` + `call_closure` directly in `Funs.lean` to prove `¬ ∃ r, <FunsDef> ... = Aeneas.Std.Result.ok r` across `massert`/comparison bounds, `PartialEq.ne`/`eq` alias checks, and `require_auth` failure propagation) and `_build_refutation_reachability_spec` (proving reachability past early guards on concrete `witness_args` in `Funs.lean`), verifying each via `aeneas_module.verify_theorem` with zero `axiom`s, `#audit_local_soroban_theorem`, `#emit_soroban_theorem_type`, and `#assert_module_standard_axioms`. If a flaw is structurally refutable, `witness_replay.replay_call` tests the concrete witness natively; only Lean refutation + native execution confirmation earns `refuted_confirmed` (otherwise `refuted_lean_only` or `open_unverified`).

### 3.5 Direct `Funs.lean` Proof/Refutation Binding (`aeneas_module.py`, `FixedPointMathSpecs.lean`, `DraftBridge.lean`)

- **Parametric `SDK` Elaboration (`cli/srbl_core/aeneas_module.py`):**
  - `elaborate_single` and `elaborate_composed` ingest `TypesExternal_Template.lean`, `Types.lean`, `FunsExternal_Template.lean`, and `Funs.lean`.
  - Every `axiom T ... : Type` in `TypesExternal_Template.lean` is elaborated into a nominal `inductive T ... where | token : Nat -> T ...`.
  - Every external `axiom op ...` in `FunsExternal_Template.lean` becomes a method on `class <Ns>SDK` with an `abbrev` projection `[s : <Ns>SDK]`, wrapping the `Funs.lean` body inside `section ... variable [<Ns>SDK] ... end`.
  - Shared external function names across composed modules are scoped inside each module's namespace so composed proofs have zero symbol collisions and **zero `axiom` declarations** (`_assert_no_axioms`).
  - `verify_theorem` pins `scan/report.json` digests, wraps theorems with `wrap_theorem` (`#audit_local_soroban_theorem`, `#emit_soroban_theorem_type`, `#assert_module_standard_axioms`), and executes `lake env lean` in an isolated environment.
- **Multi-Type `FixedPointMathSpecs.lean` & `DraftBridge.lean`:**
  - `FixedPointMathSpecs.lean` proves `IsFloor` / `IsCeil` / `IsFloorSigned` / `IsCeilSigned`, division-by-zero/overflow specs, and mutual-exclusivity refutation lemmas (`isFloorSigned_ne_isCeilSigned_of_not_dvd`, `isFloor_ne_isCeil_of_not_dvd`) across **all six numeric widths** (`i64`, `u64`, `i128`, `u128`, `i256`, `u256`).
  - `DraftBridge.lean` adds `checked_add`/`checked_sub`/`checked_mul`/`checked_div` value unpackers across `IScalar`/`UScalar`, `I32`/`U32`, `I64`/`U64`, `I128`/`U128`, and `I256`/`U256`.
  - `llbc_accounting.py` expands `_EXTRACTED_SPECS` across all 6 numeric types plus 6-width `RawDiv` theorem specs (`IScalar.div`/`UScalar.div` for `i32`/`i64`/`i128`/`u32`/`u64`/`u128` via `DraftBridge`), emits quantified/unfolded `Funs.lean` proofs (`_verify_token_transfer_funs` proving transfer-failure abort propagation over `closure_defs` + `ResultLemmas.bind_eq_ok`, and `_funs_binding_for` elaborating and auditing `Funs.lean` symbols with zero tautological theorems), fixes `_STORAGE_SET_RE` to match `Persistent::set`/`Instance::set`/`Temporary::set`, captures `rounding_sites` fallback on `path_summarized` endpoints, distinguishes nested scaled `soroban_fixed_point_math` calls from unscaled inline `(a / b) * c` in `_find_div_before_mul_in_path` (eliminating false positives while preserving genuine `div_before_mul` Lean refutations + native replay), suppresses heuristic mixed `floor`/`ceil` flags absent native replay confirmation, and fails closed as `replay_unconfirmed` (`status="open"`) whenever a rounding or `div_before_mul` refutation lacks confirming `witness_replay.replay_call` execution.
- **Direct `Funs.lean` Projections & Fail-Closed Refutation/Shadow Guards (`map_drafts.py`, `keyed_drafts.py`, `draft_bridge.py`, `reviewed_claims.py`):**
  - `map_drafts.discharge` requires confirming `witness_replay` evidence (`replay_evidence["status"] == "confirmed"`) before granting `refuted_under_model` (otherwise remaining open as `unchecked_counterexample`). Non-refuted IR-extracted `map_drafts` retain `status="checked_under_model"` with `correspondence="open"` and an explicit assumption stating they cover the extracted straight-line IR effect model rather than compiled `Funs.lean` execution, while `draft_bridge.discharge` bridges `keyed_member_reconciliation` directly to `Funs.lean` (`_ground_over_funs_lean` remains removed, avoiding tautological `∃ r, fn = r` claims).
  - Unbridged `keyed_drafts.py` standalone `Int -> Int` `def step` models remain fail-closed as `ungrounded_shadow_blocked` (`replay="shadow_only"`) until bridged to `Funs.lean` via `draft_bridge.py` + `DraftBridge.lean`.
  - `reviewed_claims._behavioral_projection` extracts non-tautological `massert` / `Result.fail` propagation specs directly from `decl.block` in `Funs.lean` (eliminating tautological `rfl` promotion).

### 3.6 Generalized Native `testutils` Replay, Reporting & AI Providers

- **`witness_replay.py`:** Copies the crate/workspace into a temporary directory preserving `Cargo.lock`, always runs `cargo test --offline` with `RUSTC_WRAPPER=""` and `RUSTUP_AUTO_INSTALL="0"`, resolves per-package Rust toolchains via `sdk_versions` (`_replay_toolchain`) with automatic `error[E0512]` `1.8x` fallback retry (`_fallback_18x_toolchain`), pins `toolchain` inside the `input_sha` cache key with stale `E0512` cache bypass (`_stale_e0512_cached`), walks multi-file `mod` trees (`crate_modules`), matches `impl Trait for Contract` and `#[contractimpl(contracttrait)]` in `_contract_type`, and handles rich Soroban ABI types (`Vec`, `Map`, `Bytes`, `BytesN`, `Symbol`, `String`, `Option`, `#[contracttype]` structs/enums).
- **`repository_report.py`:** Emits `repository.json`, `repository.md`, `REPORT.md`, and `junit.xml` including the **Parameter Validation Matrix** (`arg_validation`), **Cross-Contract Verification Graph** (`cross_contract`), **Accounting math proofs & refutations**, **Lean standard-axiom receipts**, and **Fail-Closed Blocked & Open Diagnostics** (`ungrounded_shadow_blocked`, `open_unverified`).
- **AI Providers (`routing.py`, `providers.py`, `freeform_proof.py`):** `freeform_proof.unified_context` and `freeform_proof.elaborate_and_search` supply `aeneas_module`-elaborated `Funs.lean` slices alongside `llbc_effects`, `arg_validation`, and `cross_contract` summaries into `claude` and `codex` (`gpt-5.6-sol`) with Lean error-diagnostic retry loops.

---

## 4. Cross-Contract Call Formal Verification Architecture (R3)

Real Soroban protocols split state and authority across multiple workspace contracts (e.g., pools, vaults, factories, controllers, and shared interface crates). R3 introduces an end-to-end automated pipeline for cross-contract discovery, collision-free multi-crate Aeneas extraction, Lean 4 host-dispatch bridging, and composed proofs/refutations.

### 4.1 Cross-Contract Call Detection & Workspace Graph (`cli/srbl_core/cross_contract.py`)

`discover_workspace_graph(scan_report, workspace)` produces a `srbl-cross-contract-graph-v1` document covering every workspace contract and call edge:

- **Supported Mechanisms:**
  1. `#[contractclient(name = "...")]` traits (including `interfaces/*` crates as in `rs-lending-xlm` and `cross-vault`), matched to unique workspace implementing crates.
  2. `soroban_sdk::contractimport!(file = "...")` (as in `blend-contracts-v2`), mapping `<name>.wasm` back to workspace `cdylib` members (`workspace_contract`) or flagging external Wasm (`external_opaque_wasm`).
  3. `soroban_sdk::token::{Client, TokenClient, StellarAssetClient}` (`token_sac`).
  4. Raw `env.invoke_contract` / `env.try_invoke_contract` (as in `zenex-contracts`), including `#[cfg(...)]`-aware source parsing and LLBC effect fallback.
- **Per-Edge Security Metadata:**
  - `target_origin` (`storage` | `arg` | `self` | `constant`) and `target_validated` (whether a caller-supplied `Address` argument is checked against a stored/self/constant address prior to invocation).
  - `auth_entries` (`authorize_as_current_contract` / `ContractContext { contract, fn_name, args }` grant trees).
  - `return_handling` (`strict` | `checked_try` | `unchecked_ignored_try`), using fail-closed `_classify_try_return` checks over `match` error/wildcard arms, `if let Ok ... else ...`, and `if .is_err()` blocks (not just `let _ =` / `.ok()`), and failing closed on multiple workspace candidates as `ambiguous_workspace_callee` (`open_ambiguous_callee`).
  - `has_pre_call_read` / `has_post_call_write` flags for stale-state / post-call mutation checks.

### 4.2 Collision-Free Per-Crate Aeneas Extraction

As documented in [Per-crate SDK shim names](../aeneas-bridge/PER_CRATE_SHIM.md), Charon embeds the defining Rust crate's package name into Lean item paths (`soroban_sdk_aeneas_shim.Env`), causing redeclaration collisions whenever two contracts are imported together.

`cross_contract.extract_contract_crate` and `extract_workspace_pair` eliminate all collisions without modifying Charon or duplicating shim sources:

1. For each crate `C_i`, `per_crate_shim_names` derives deterministic, collision-checked wrapper package names (`_assert_no_shim_collisions`, checking `-` -> `_` normalization and Lean namespaces):
   - `srbl_sdk_shim_<sanitized>_<h6 >` pointing at `aeneas-bridge/rust/soroban-sdk-aeneas-shim/src/lib.rs`,
   - `srbl_oz_shim_<sanitized>_<h6 >` pointing at `aeneas-bridge/rust/stellar-oz-aeneas-shim/src/lib.rs` with `soroban-sdk-aeneas-shim = { package = "srbl_sdk_shim_<sanitized>_<h6 >", path = "../sdk" }`,
   - `srbl_fpm_shim_<sanitized>_<h6 >` pointing at `aeneas-bridge/rust/fixed-point-math-1.3.0/src/lib.rs` with `soroban-sdk = { package = "srbl_sdk_shim_<sanitized>_<h6 >", path = "../sdk" }`,
   - plus rewritten workspace path dependency manifests (`_rewrite_dep_crate`) wired to the crate's per-crate shims.
2. Aeneas runs with `-namespace <CrateNs_i> -subdir <CrateNs_i> -split-files`, emitting disjoint `<CrateNs_i>/{TypesExternal_Template,Types,FunsExternal_Template,Funs}.lean` verified to contain zero residual `soroban_sdk_aeneas_shim.` references.
3. `provenance.json` / `pair.json` pin all wrapper manifests, shared shim sources, LLBC digests (including `llbc_lower` / `diverging_calls`), and generated `.lean` digests.
4. **Nested Job-Slot Deadlock Prevention (`_in_heavy_slot`):** When `srbl` itself runs inside an outer `~/.srbl-coordination/heavy.sh` slot (detected via `/proc/self/fd` `heavy-slot-*` descriptors or parent process cmdline), `_run_tool` executes `charon`/`aeneas` directly instead of re-acquiring a nested `heavy.sh` slot, preventing self-deadlock during concurrent cross-contract extraction.

### 4.3 Formal Host Bridge (`SorobanLean.SDK.CrossContract` <-> `SorobanLeanAeneas.CrossContract`)

```text
  SorobanLean.SDK.CrossContract (Host Dispatch Semantics)
   ├─ withAuthGrants / strictWithGrants / attemptWithGrants
   ├─ addScopedGrants / clearScopedGrants (invokerTrackers restoration)
   └─ prepared_reentry (checkReentry .prohibited s.activeFrames target.contract = .ok ())
          │
          ▼  (SorobanLeanAeneas.CrossContract)
  Formal Lifting Functor & Equivalence Theorems
   ├─ liftDispatch / liftDispatchRecoverable : Dispatch.Action α → EnvState → Result (... × EnvState)
   ├─ liftDispatch_strict_eq        (agrees with HostBridge.invokeContract + caller decode)
   ├─ liftDispatch_attempt_eq       (agrees with HostBridge.tryInvokeContract + TryResult/InvokeError)
   ├─ liftDispatchRecoverable_invoke_eq
   ├─ crossCall_preserves_caller_storage / liftDispatch_crossCall_preserves_caller_storage
   └─ strict_preserves_env / attempt_preserves_env / liftDispatch_{strict,attempt}_preserves_env
```

Key semantic guarantees proved in Lean 4:
- **Scoped Authorization Grants:** `withAuthGrants` pushes `InvokerContractAuthEntry` grants onto `s.auth` (or `s.signedAuthorization`) via `addScopedGrants` and strips residual invocation-scoped trackers on completion or rollback via `clearScopedGrants`, preserving `activeFrames` and `events`.
- **Reentrancy & Caller Storage Isolation:** From `SorobanLean.SDK.CrossContract.prepared_reentry`, `prepared_non_self` and `crossCall_preserves_caller_storage` prove that any non-panicking `.prohibited` cross-contract invocation targets a distinct contract (`target.contract ≠ env.ctx.contractId`) and leaves every caller storage slot `env.ctx.storage.slot dur key` unchanged whenever the callee only mutates its own slots.
- **Transactional Rollback Preservation:** `liftDispatch_strict_preserves_env` and `liftDispatch_attempt_preserves_env` lift `Satisfies` + `Rollback`-stable invariants `Inv : EnvState → Prop` across `strict` panics and `attempt` recoverable `Err` branches.

### 4.4 Compositional Proofs, Refutations & Multi-Contract Replay (`cli/srbl_core/cross_contract_proofs.py`)

`verify_edge(edge, caller_elab, callee_elab, lean_lib, ...)` produces `srbl-cross-contract-proofs-v1` verdicts directly over composed `ElaboratedModule` definitions (`CallerMod.Funs` + `CalleeMod.Funs` + `SorobanLeanAeneas.CrossContract`):

1. **Host Dispatch Bridge Verification (`_verify_host_dispatch_bridge`):** Checks `cross_dispatch_attempt_bridge` or `cross_dispatch_strict_storage_bridge` over `composed` with `#audit_local_soroban_theorem` and `#assert_module_standard_axioms`.
2. **Callee-Trust & Return-Handling Theorems Directly on `Funs.lean`:**
   - *Untrusted Target (`target_origin == "arg"` without validation):* `_build_untrusted_callee_refutation` proves `CallerMod.Funs.<ep>` reaches and executes the cross-call with `target ≠ stored_target` (`status = "refuted_untrusted_callee"`).
   - *Validated Target:* `_build_validated_callee_theorem` proves rogue targets trap (`fail Error.assertionFailure`).
   - *Unchecked `try_invoke_contract` (`unchecked_ignored_try`):* `_build_refute_unchecked_try_theorem` proves in Lean that even when `CalleeMod.Funs.<ep>` returns `Result.Err ...` (or `InvokeError`), `CallerMod.Funs.<ep>` ignores the error and returns `ok ...`, mutating caller state (`status = "refuted_unchecked_try"`).
   - *Checked `try_` / `strict`:* `_build_checked_try_theorem` / `_build_strict_rollback_theorem` compose `CalleeMod.Funs` failure specifications with `liftDispatch (attemptWithGrants / strictWithGrants ...)` to prove that child failure propagates as `fail Error.panic` (`status = "proved_composed"`).
3. **Fail-Closed Dispositions & Safety Gates:** Edges with `callee_kind == "external_opaque_wasm"` stay `open_external_callee`; ambiguous workspace targets stay `open_ambiguous_callee`; missing per-crate extractions stay `open_unverified`. Even after `verify_theorem`, `verify_edge` gates final credit on `auth_check` (`open_auth_scope` on `refuted_auth_scope`), `reentrancy_check` (`open_reentrancy_warning` on `warning_untrusted_post_write`), `axioms_ok` (`open_unverified` on any theorem failure), and native replay confirmation (`refuted_lean_only` when `harness["status"] != "confirmed"`).
4. **Generic ABI-Driven Multi-Contract Replay (`build_replay_harness`, `run_multi_contract_replay`):**
   - Uses `_inspect_contract_abi`, `_render_rust_call_args`, and `_rust_default_ret_expr` (zero fixture hardcoding) to discover contract structs, constructors/initializers, getters, pause setters, and endpoint signatures automatically across arbitrary workspace crates, generating either dual-contract `Caller` + `Callee` `testutils` replays (`unchecked_ignored_try`) or a deterministic `MockMaliciousCallee` (`unvalidated_callee`).

---

## 5. Trust Boundaries, Axiom Audit & Synthetic Evals

### 5.1 Standard-Axioms Guarantee & ProofAudit Gate

Every generated and verified Lean 4 theorem across `SorobanLean/`, `aeneas-bridge/`, `aeneas_module.py`, `arg_validation.py`, `llbc_accounting.py`, `map_drafts.py`, `draft_bridge.py`, and `cross_contract_proofs.py` is gated by `SorobanLean.ProofAudit` (`aeneas-bridge/SorobanLeanAeneas/Audit.lean`):

- `#audit_local_soroban_theorem <name>` and `#audit_soroban_theorem <name>` traverse the transitive kernel dependency graph of every constant in the theorem's type and proof term.
- `#assert_module_standard_axioms` and `#assert_standard_axioms` enforce that **only** Lean's three standard axioms are used:
  `propext`, `Quot.sound`, `Classical.choice` — with **zero `sorry`**, zero `axiom` declarations, zero `native_decide`/`unsafe`/`implemented_by`/`extern` escape hatches (`_FORBIDDEN_LEAN` in `aeneas_module.py`, `_WORDS`/`_COMMAND` in `freeform_proof.py`).
- `#emit_soroban_theorem_type <name>` outputs `SRBL_THEOREM_TYPE` JSON so Python callers lock the elaborated statement's SHA-256 against the frozen obligation.

### 5.2 Explicit Host, Compiler & Extraction Trust Boundaries

As specified in [Translation assumptions](TRANSLATION_ASSUMPTIONS.md), [Model coverage](MODEL_COVERAGE.md), and [Evidence contract](verification/CONTRACT.md):

1. **Trusted Computing Base (TCB):** Rust compiler + Charon + Aeneas, Lean 4 kernel, `SorobanLean` protocol-30 host model (`production_host` correspondence remains an explicit open assumption), and the Rust shims in `aeneas-bridge/rust/`.
2. **Recorded Extraction Transforms:** Diverging-call termination (`diverging_calls.py` -> `contract.rewrite.json`), generic LLBC lowering (`llbc_lower.py` -> `contract.lower.json`), `#[contracttype]`/`#[contractevent]` `KEYS` const-to-local rewrite (`macro_keys.py` -> `srbl-macro-keys.json`), and function-item eta-expansion (`fn_item_eta.py` -> `srbl-fn-item-eta.json`) are each hash-pinned and surfaced in report `assumptions`.
3. **Fail-Closed Credit Rules:**
   - Unbridged `keyed_drafts.py` standalone `Int` shadow models (without `draft_bridge.py`) stay `ungrounded_shadow_blocked`; IR-extracted `map_drafts.py` checks carry `checked_under_model` with explicit `correspondence = open` (never promoted to `source_proved`).
   - External opaque Wasm callees stay `open_external_callee`.
   - Lean refutations without passing native `testutils` replay stay `refuted_lean_only` (never promoted to `refuted_confirmed`).

### 5.3 Privacy Hygiene Gate (`cli/tests/test_privacy_hygiene.py`)

To guarantee R5 permanently in CI and local development:
- Scans all `git ls-files` paths and file contents against `FORBIDDEN_TOKEN_SHA256` (curated SHA-256 digests of normalized lowercase private identifiers—containing zero raw private strings inside the repository) plus optional `$SRBL_FORBIDDEN_TERMS_FILE`.
- Verifies zero `blend_*` or `*_bridge/calls/codec/helpers/proofs.py` protocol modules or tests remain in `cli/srbl_core/` or `cli/tests/`.
- Asserts via Python AST inspection that zero module-level `_REVIEWED`, `_CASES`, `_FILES`, `_BOUNDARY`, `_PINS`, or `_CALLS` hardcoded protocol tables remain in `cli/srbl_core/`.

### 5.4 Synthetic Evaluation Suites (`cli/evals/`)

In addition to the existing security-twin, map-ledger (SDK `20.5.0`/`22.0.7`/`30.0.0`), and translation-coverage cases, `cli/evals/fixtures/` includes three new paired buggy/fixed evaluation suites with self-contained lockfiles under `cli/evals/fixtures/locks/`:

| Fixture Crate(s) | Target Vulnerability Class | Paired Eval Cases (`cli/evals/cases/`) | What Is Verified / Refuted |
|---|---|---|---|
| `math-vault` | Arithmetic truncation & precision loss | `math-trunc-cast-{buggy,fixed}`, `math-div-before-mul-{buggy,fixed}` | `i128 as u32` silent truncation vs checked `try_into`; `(amount / scale) * price` intermediate truncation vs widened `I256::mul` -> `div`. |
| `arg-guard-vault` | Endpoint signature argument validation | `arg-unbounded-fee-{buggy,fixed}`, `arg-zero-neg-amount-{buggy,fixed}`, `arg-aliased-addr-{buggy,fixed}` | Missing `fee_bps <= MAX_FEE_BPS` check; missing `amount > 0` check on signed `i128` withdraw; missing `from_token != to_token` and allowlisted token check before balance mutation. |
| `cross-vault` (`caller-vault`, `callee-pool`, `interfaces/pool-iface`) | Multi-crate cross-contract verification | `cross-call-unchecked-try-{buggy,fixed}`, `cross-call-unvalidated-callee-{buggy,fixed}` | Ignoring `try_invoke_contract` `Err` and crediting `invested += amount` (`CallerVault` + `CalleePool` replay); invoking caller-supplied `pool: Address` with `authorize_as_current_contract` without checking `pool == stored_pool` (`MockMaliciousCallee` replay). |

### 5.5 Validation & Live Workspace Results

End-to-end validation was executed across `SorobanLean`, `aeneas-bridge`, `cli/tests/`, the public offline evaluation suite, and live AI-assisted (`claude` / `codex`) workspace runs on all public and private reference corpora (with private SDK 20.5 artifacts written strictly under `~/.srbl-private-evals/`).

#### A. Translation & LLBC Extraction Coverage (Targets 1 & 2)

Restoring Cargo mirror-independent `macro_keys.py` matching, `scan_cache.py` scanner/shim digest keying, sub-LLBC fallback, panic-arm budget exclusion, and `_LinearExtractor` / `_cfg_summarize_endpoint` summarization achieved **100% native translation** (`0` shim, `0` `adapter_required`) and **100% LLBC extraction** (`0` `unavailable`, `0` `unsupported`, `0` `too_many_paths`) across every corpus:

| Workspace / Corpus | SDK Line | Native Translation | LLBC Extraction |
|---|---|---|---|
| `blend-contracts-v2` (`pool` + `backstop`, plus `pool-factory`) | `22.0.7` | `44/44` (`+ 3/3` `pool-factory`) | `44/44` extracted |
| `rs-lending-xlm` (`pool`; full workspace across all 10 packages) | `28.0.0` | `25/25` (`pool`) | `25/25` (`pool`), `246/246` across 10 packages |
| `zenex-contracts` (all 6 crates) | `26.1.1` | `97/97` | `97/97` extracted |
| `<private-sdk20-repo>` (private SDK 20.5 workspace) | `20.5.0` | `33/33` | `33/33` extracted |

#### B. Live Hybrid Workspace & Public Eval Results (Target 3)

| Target / Suite | Provider & Requests | Exit | Verified Accounting, Storage Frame, & `arg_validation` Outcomes |
|---|---|---|---|
| `blend-contracts-v2` (`pool` + `backstop`) | Live `claude` (`40` reqs) | `3` | `44/44` native, `44/44` extracted; `23/23` rounding proved; `10/10` `field_delta` proved; `266` `storage_frame` checked (`5` open); `0` `div_before_mul`/rounding false positives; `82` `arg_validation` rows (`36 proved_guarded`, `23 refuted_lean_only`, `23 open_unverified`). |
| `rs-lending-xlm` (`pool`) | Live `codex` (`40` reqs) | `3` | `25/25` native, `25/25` extracted; `4/4` rounding proved; `4/4` `token_transfer` proved; `0` refuted; `39` `arg_validation` rows (`16 proved_guarded`, `2 refuted_confirmed` via native replay, `12 refuted_lean_only`, `9 open_unverified`). |
| `zenex-contracts` (all 6 crates) | Live `codex` (`40` reqs) | `3` | `97/97` native, `97/97` extracted; `15/15` rounding proved; `6/6` `field_delta` proved; `5/10` `token_transfer` proved; `18` `storage_frame` `checked_under_model` (`conditional` in `accounting()`, `9` open); `0` refuted; `144` `arg_validation` rows (`34 proved_guarded`, `28 refuted_lean_only`, `82 open_unverified`). |
| `<private-sdk20-repo>` (artifacts strictly in `~/.srbl-private-evals/`) | Live `claude` (`22` reqs) | `3` | `33/33` native, `33/33` extracted; `29` accounting proofs + `6` `div_before_mul` refutations; `76` `arg_validation` rows. |
| Public Offline Eval Suite (`run_evals.py --suite public --arm offline --allow-dirty`) | `offline` | `0` | `37/37` passed (`0` failed; `goals met 30, unmet 7` — the 7 unmet goals require a live AI provider to flag counter-scenarios). |

#### C. Gate 1 Repository Verification Checks

| Gate Check | Scope | Result |
|---|---|---|
| `cli/tests/` (`unittest discover -s tests`) | Full CLI unit & integration suite (`test_privacy_hygiene.py` included) | `1088` tests run (`1025` passed, `63` skipped, `0` failed); privacy hygiene `6/6` passed. |
| `cli/evals/run_evals.py --suite public --arm offline` | Public synthetic & twin eval suite | `37/37` passed (`0` failed). |
| `lake build` (root `SorobanLean` + `aeneas-bridge`) | Lean 4 host, SDK, OZ, bridge, and cross-contract libraries | Clean build (`0` errors, standard axioms only, zero `sorry`). |
| Rust shims & bridge scripts | `aeneas-bridge/rust/*` and per-crate shim checks | Clean build and pass. |
