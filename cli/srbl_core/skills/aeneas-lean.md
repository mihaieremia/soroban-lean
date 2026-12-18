---
name: aeneas-lean
version: 1
description: Packet carries Aeneas-extracted Lean (Result monad, Std scalars, SDK externals); read it and map SDK calls onto soroban-lean models.
stages: [proof, propose]
classes: [aeneas]
triggers: [aeneas, "result.ok", bind_ok, "⦃", "std.u32", "std.i128", "#u32", "#i128", "soroban_sdk.", "insts.", "controlflow", massert]
links: [aeneas-bridge/SorobanLeanAeneas/ResultLemmas.lean, aeneas-bridge/SorobanLeanAeneas/Tactics.lean, aeneas-bridge/SorobanLeanAeneas/DraftBridge.lean, aeneas-bridge/SorobanLeanAeneas/SdkModels.lean, aeneas-bridge/SorobanCollectionModel.lean, cli/srbl_core/aeneas_module.py, docs/TRANSLATION_ASSUMPTIONS.md]
---
## Checks
1. Every extracted fn returns `Result α`: `ok v`, or `fail .integerOverflow`/`.divisionByZero`/`.panic`/`.assertionFailure`. `do let x ← m; k x` is bind; `bind_ok : (ok x >>= f) = f x`.
2. Scalars are `Std.U32`, `Std.I64`, `Std.U64`, `Std.I128`, `Std.U128`, `soroban_sdk_aeneas_shim.I256`, `soroban_sdk_aeneas_shim.U256` with `.val : Nat/Int`. `+ - *` fail on overflow; `/` and `%` fail on 0. Reason about `.val`, never raw Nat.
3. Rust `x / y` on signed integers truncates toward zero; Lean `Int./` is floor for `0 < d`. Never conflate them.
4. Loops: `loop body x` with `ControlFlow.cont/done`; iterate-style goals are `(fun a => a >>= f)^[n] (ok s)`, proved by induction on `n`.
5. Trait methods are `Type.Insts.TraitName.method`; `«from»` quotes Lean keywords. Copy names exactly from `Funs.lean`.
6. Modules are elaborated via `aeneas_module.py` using SDK typeclass parameters; externals stay parametric behind `Sdk` instances unless constrained by premises.
7. `panic_with_error!` became an explicit panic on its return edge; Wasm and host correspondence stay open (docs/TRANSLATION_ASSUMPTIONS.md).
8. Proofs run with `#audit_local_soroban_theorem` and `#assert_module_standard_axioms` (only `propext`, `Quot.sound`, `Classical.choice`, zero `sorry`). Providers cannot add imports.
## Theorem shapes
- Total rule: `∀ args, f args ⦃ r => P args r ⦄` (WP; `WP.spec_ok` turns `ok v ⦃ P ⦄` into `P v`).
- Conditional: premises `g x = ok y →` for each opaque call, conclusion `f args = ok v` or `= <do-block>`.
- Failure: `f args = fail .integerOverflow` when bounded (`UScalar.tryMk`, `check_bounds`), or `.panic` on guard failure.
- Bridge lemmas (only when imported): `ResultLemmas.bind_eq_ok`, `spec_imp_eq_ok`, `massert_eq_ok`, `i128_add_eq_ok`, `DraftBridge.guard`, `DraftBridge.key_guard`, `draft_bridge`.
- Storage/host: `HostBridge.storageGet_after_set`, `storageSet_preserves_other_slots`, `liftHost_ok_iff`, `runAtomic_ok`; SDK map `get_set_ne`; `SorobanCollectionModel`.
- Unified single/multi-module elaboration: `aeneas_module.elaborate_single` / `elaborate_composed`; never use ungrounded `def step` shadow models.
## Counterexample hypotheses
- Operand at `cMax`/`cMin`: checked op fails, so `= ok` is false without a bound premise.
- Divisor 0; `i128` MIN / -1; negative numerator with truncating division; unvalidated lossy cast.
- Opaque call result unconstrained: a statement that needs its value without a premise stays open, not proved.
## Output
- proof: return valid Lean tactic lines naming lemmas from the packet or imports; never emit declarations, `sorry`, or non-standard axioms.
- propose: write statements over `.val` and `Result` bound directly to extracted `Funs.lean` symbols.
