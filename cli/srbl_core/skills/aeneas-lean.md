---
name: aeneas-lean
version: 1
description: Packet carries Aeneas-extracted Lean (Result monad, Std scalars, SDK externals); read it and map SDK calls onto soroban-lean models.
stages: [proof, propose]
classes: [aeneas]
triggers: [aeneas, "result.ok", bind_ok, "⦃", "std.u32", "std.i128", "#u32", "#i128", "soroban_sdk.", "insts.", "controlflow", massert]
links: [aeneas-bridge/SorobanLeanAeneas/ResultLemmas.lean, aeneas-bridge/SorobanLeanAeneas/Tactics.lean, aeneas-bridge/SorobanLeanAeneas/HostBridge.lean, aeneas-bridge/SorobanLeanAeneas/SdkModels.lean, aeneas-bridge/SorobanCollectionModel.lean, aeneas-bridge/PER_CRATE_SHIM.md, docs/TRANSLATION_ASSUMPTIONS.md]
---
## Checks
1. Every extracted fn returns `Result α`: `ok v`, or `fail .integerOverflow`/`.divisionByZero`/`.panic`/`.assertionFailure`. `do let x ← m; k x` is bind; `bind_ok : (ok x >>= f) = f x`.
2. Scalars are `Std.U32`, `Std.I128`, ... with `.val : Nat/Int`; literals `7#u32`, `0#i128`. `+ - *` are checked and fail on overflow; `/` and `%` fail on 0. Reason about `.val`, never raw Nat.
3. Rust `x / y` on `i128` truncates toward zero; Lean `Int./` is floor for `0 < d`. Never conflate them.
4. Loops: `loop body x` with `ControlFlow.cont/done`; iterate-style goals are `(fun a => a >>= f)^[n] (ok s)`, proved by induction on `n`.
5. Trait methods are `Type.Insts.TraitName.method`; `«from»` quotes Lean keywords. Copy names exactly from the packet.
6. Externals (SDK, cross-contract) are opaque: in reviewed claims they are `SDK.opN` fields of `[host : SDK]`; their behaviour comes only from the statement's premises (`f args = ok v`).
7. `panic_with_error!` became an explicit panic on its return edge; event payloads are opaque; Wasm and host correspondence stay open (docs/TRANSLATION_ASSUMPTIONS.md).
8. A name is usable only if the file imports it. Reviewed claims import only `Aeneas`; source rules import the extraction plus `SorobanLean.ProofAudit`; bridge lemmas need `SorobanLeanAeneas.*` imports. Providers cannot add imports.
## Theorem shapes
- Total rule: `∀ args, f args ⦃ r => P args r ⦄` (WP; `WP.spec_ok` turns `ok v ⦃ P ⦄` into `P v`).
- Conditional: premises `g x = ok y →` for each opaque call, conclusion `f args = ok v` or `= <do-block>`.
- Failure: `f args = fail .integerOverflow` when the bound is exceeded (`UScalar.tryMk`, `check_bounds`).
- Bridge lemmas (only when imported): `ResultLemmas.bind_eq_ok`, `spec_imp_eq_ok`, `massert_eq_ok`, `i128_add_eq_ok`, `tryMk_i128_eq_ok`, `i128_bounds`, `u32_bounds`; `Tactics.aeneas_unwrap`, `result_ok_bind`.
- Storage/host: `HostBridge.storageGet_after_set` (needs codec round-trip), `storageSet_preserves_other_slots`, `liftHost_ok_iff`, `runAtomic_ok`; SDK map `get_set_ne`; `SorobanCollectionModel` via `bind_soroban_collections`.
- Per-crate shims: a theorem proved for `soroban_sdk_aeneas_shim` reaches another crate's names only through `transport_theorems M with src => dst`; Lean re-checks each copy (PER_CRATE_SHIM.md).
## Counterexample hypotheses
- Operand at `cMax`/`cMin`: the checked op fails, so an `= ok` conclusion is false without a bound premise.
- Divisor 0; `i128` MIN / -1; negative numerator with truncating division.
- Opaque call result unconstrained: a statement that needs its value but has no premise is unprovable, not false.
## Output
- proof: name lemmas only from the packet's code or imports; an unprovable goal stays open with the reason.
- propose: write statements over `.val` and `Result`; never replace a checked op by unbounded arithmetic.
