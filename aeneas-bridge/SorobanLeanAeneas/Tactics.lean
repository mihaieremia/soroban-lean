import Aeneas
import SorobanLean
import SorobanLeanAeneas.Types
import SorobanLeanAeneas.ResultLemmas
import SorobanLeanAeneas.HostBridge
import SorobanLeanAeneas.SacConservation
import SorobanLeanAeneas.CrossContract
import SorobanLeanAeneas.ConcreteWitness
import SorobanLeanAeneas.Audit

/-! # Domain Tactic Pack for Aeneas + Soroban Verification

Eliminates repetitive Aeneas `Result` + `SorobanLean` host-bridge proof boilerplate via four
composable, standard-axiom-only Lean 4 domain tactics:

1. `aeneas_unwrap_step` / `aeneas_unwrap`:
   Repeatedly decomposes monadic binds (`Result` and `Except`), extracts `massert` and
   `requireCond` propositions, eliminates dead `fail` / `error` / `throw` `if`-branches,
   unpacks `IScalar.tryMk .I128` and `I128` checked arithmetic, unwraps `liftHost` /
   `liftStorageError`, and injects `ok.injEq` + pair equalities.
2. `soroban_rollback`:
   Discharges rollback and rejection goals (`flow = .error _`, `flow = fail _`,
   `match flow with | .error _ => True | .ok _ => False`, `HostBridge.runAtomic ... = (_, st)`,
   `LedgerState.runAtomic ... = (_, st)`) by unfolding monadic binds, rewriting with failure
   hypotheses, and eliminating dead branches.
3. `soroban_frame`:
   Discharges storage-slot non-aliasing (`slot1 ≠ slot2`), `Storage.updateSlot` non-interference,
   and `HostBridge.storageGet` / store frame-preservation across distinct durabilities, distinct
   contract IDs, and distinct `RuntimeVal` key tags (`SacContractBalance.key`,
   `LedgerState.nonceKeyVal`, `.executableTag`, `.vector [.symbol tag.toUTF8, ...]`).
4. `soroban_witness`:
   Discharges concrete non-vacuity witness side-conditions (`SacContractBalance.Fits`,
   `PermissiveCtx.withContract`, concrete `PermissiveCtx`, `BitVec` / `UInt32` / `Int` bounds,
   list membership `owner ∈ parties`, `parties.Nodup`, and distinct concrete contract IDs).
-/

namespace SorobanLeanAeneas.Tactics

open Lean Meta Elab Tactic
open Aeneas Aeneas.Std Result
open SorobanLean.Host
open SorobanLean.SDK

/-! ## 1. Unwrap Structural Lemmas (`aeneas_unwrap`) -/

theorem unwrap_result_bind {α β : Type _} {m : Result α} {k : α → Result β} {y : β}
    (h : Bind.bind m k = ok y) : ∃ x, m = ok x ∧ k x = ok y :=
  ResultLemmas.bind_eq_ok h

theorem unwrap_result_raw_bind {α β : Type _} {m : Result α} {k : α → Result β} {y : β}
    (h : (m >>= k) = ok y) : ∃ x, m = ok x ∧ k x = ok y :=
  ResultLemmas.bind_eq_ok h

theorem unwrap_except_bind {ε α β : Type _} {m : Except ε α} {k : α → Except ε β} {y : β}
    (h : Bind.bind m k = Except.ok y) : ∃ x, m = .ok x ∧ k x = .ok y := by
  cases m with
  | error e => simp [Bind.bind, Except.bind] at h
  | ok x => exact ⟨x, rfl, h⟩

theorem unwrap_except_raw_bind {ε α β : Type _} {m : Except ε α} {k : α → Except ε β} {y : β}
    (h : Except.bind m k = Except.ok y) : ∃ x, m = .ok x ∧ k x = .ok y := by
  cases m with
  | error e => simp [Except.bind] at h
  | ok x => exact ⟨x, rfl, h⟩

theorem unwrap_massert {P : Prop} [Decidable P] {u : Unit}
    (h : massert P = ok u) : P ∧ u = () := by
  cases u
  exact ⟨ResultLemmas.massert_eq_ok h, rfl⟩

theorem unwrap_requireCond {c : Bool} {u : Unit}
    (h : CrossContract.requireCond c = ok u) : c = true ∧ u = () := by
  cases u
  exact ⟨CrossContract.requireCond_eq_ok h, rfl⟩

theorem unwrap_ite_else_fail {α : Type _} {c : Prop} [Decidable c]
    {t : Result α} {e : Error} {r : α}
    (h : (if c then t else fail e) = ok r) : c ∧ t = ok r := by
  by_cases hc : c
  · simp [hc] at h; exact ⟨hc, h⟩
  · simp [hc, Result.fail_eq_vis] at h

theorem unwrap_ite_then_fail {α : Type _} {c : Prop} [Decidable c]
    {e : Error} {t : Result α} {r : α}
    (h : (if c then fail e else t) = ok r) : ¬ c ∧ t = ok r := by
  by_cases hc : c
  · simp [hc, Result.fail_eq_vis] at h
  · simp [hc] at h; exact ⟨hc, h⟩

theorem unwrap_ite_else_error {ε α : Type _} {c : Prop} [Decidable c]
    {t : Except ε α} {e : ε} {r : α}
    (h : (if c then t else Except.error e) = Except.ok r) : c ∧ t = .ok r := by
  by_cases hc : c
  · simp [hc] at h; exact ⟨hc, h⟩
  · simp [hc] at h

theorem unwrap_ite_then_error {ε α : Type _} {c : Prop} [Decidable c]
    {e : ε} {t : Except ε α} {r : α}
    (h : (if c then Except.error e else t) = Except.ok r) : ¬ c ∧ t = .ok r := by
  by_cases hc : c
  · simp [hc] at h
  · simp [hc] at h; exact ⟨hc, h⟩

theorem unwrap_ite_else_throw {ε α : Type _} {c : Prop} [Decidable c]
    {t : Except ε α} {e : ε} {r : α}
    (h : (if c then t else (throw e : Except ε α)) = Except.ok r) : c ∧ t = .ok r := by
  by_cases hc : c
  · simp [hc] at h; exact ⟨hc, h⟩
  · simp [hc, throw, throwThe, MonadExceptOf.throw] at h

theorem unwrap_ite_then_throw {ε α : Type _} {c : Prop} [Decidable c]
    {e : ε} {t : Except ε α} {r : α}
    (h : (if c then (throw e : Except ε α) else t) = Except.ok r) : ¬ c ∧ t = .ok r := by
  by_cases hc : c
  · simp [hc, throw, throwThe, MonadExceptOf.throw] at h
  · simp [hc] at h; exact ⟨hc, h⟩

theorem unwrap_fail_eq_ok {α : Type _} {e : Error} {r : α}
    (h : (fail e : Result α) = ok r) : False := by
  simp [Result.fail_eq_vis] at h

theorem unwrap_error_eq_ok {ε α : Type _} {e : ε} {r : α}
    (h : (Except.error e : Except ε α) = Except.ok r) : False := by
  cases h

theorem unwrap_throw_eq_ok {ε α : Type _} {e : ε} {r : α}
    (h : (throw e : Except ε α) = Except.ok r) : False := by
  simp [throw, throwThe, MonadExceptOf.throw] at h

theorem unwrap_tryMk_i128 {v : Int} {r : Std.I128}
    (h : IScalar.tryMk .I128 v = ok r) : r.val = v :=
  ResultLemmas.tryMk_i128_eq_ok h

theorem unwrap_i128_add {a b r : Std.I128}
    (h : a + b = ok r) : r.val = a.val + b.val :=
  ResultLemmas.i128_add_eq_ok h

theorem unwrap_i128_sub {a b r : Std.I128}
    (h : a - b = ok r) : r.val = a.val - b.val :=
  ResultLemmas.i128_sub_eq_ok h

theorem unwrap_i128_mul {a b r : Std.I128}
    (h : a * b = ok r) : r.val = a.val * b.val :=
  ResultLemmas.i128_mul_eq_ok h

theorem unwrap_liftHost_ok {α : Type} {res : Except HostError α} {r : α}
    (h : HostBridge.liftHost res = ok r) : res = .ok r :=
  HostBridge.liftHost_ok_iff.mp h

theorem unwrap_liftStorageError_ok {α : Type}
    {res : Except SorobanLean.Host.Storage.Error α} {r : α}
    (h : HostBridge.liftStorageError res = ok r) : res = .ok r :=
  HostBridge.liftStorageError_ok_iff.mp h

theorem unwrap_ok_inj {α : Type _} {a b : α}
    (h : (ok a : Result α) = ok b) : a = b := by
  simpa only [ok.injEq] using h

theorem unwrap_pure_result_inj {α : Type _} {a b : α}
    (h : (Pure.pure a : Result α) = ok b) : a = b := by
  change (ok a : Result α) = ok b at h
  simpa only [ok.injEq] using h

theorem unwrap_except_ok_inj {ε α : Type _} {a b : α}
    (h : (Except.ok a : Except ε α) = Except.ok b) : a = b :=
  Except.ok.inj h

theorem unwrap_pure_except_inj {ε α : Type _} {a b : α}
    (h : (Pure.pure a : Except ε α) = Except.ok b) : a = b :=
  Except.ok.inj h

private def tryEvalTactic (stx : TSyntax `tactic) : TacticM Bool := do
  let saved ← saveState
  try
    evalTactic stx
    return true
  catch _ =>
    restoreState saved
    return false

private partial def stripLetsAndBeta (e : Expr) : Expr :=
  match e.consumeMData with
  | .letE _ _ v b _ => stripLetsAndBeta (b.instantiate1 v)
  | e' =>
    if e'.isHeadBetaTarget then
      stripLetsAndBeta e'.headBeta
    else
      e'

private def isOkHead (e : Expr) : Bool :=
  match (stripLetsAndBeta e).getAppFn.constName? with
  | some ``Aeneas.Std.Result.ok
  | some ``Data.Coinductive.ITree.ret
  | some ``Except.ok
  | some ``Pure.pure => true
  | _ => false

private def clearFVar (fvarId : FVarId) : TacticM Unit :=
  liftMetaTactic1 fun g => g.tryClear fvarId

private def unwrapHypFVar (fvarId : FVarId) (contIdent? : Option Ident)
    (rawLhs rawRhs : Expr) : TacticM Bool := do
  let lhs := stripLetsAndBeta rawLhs
  let rhs := stripLetsAndBeta rawRhs
  let hTerm ← Lean.Elab.Term.exprToSyntax (mkFVar fvarId)
  let mkContIdent : TacticM Ident := do
    match contIdent? with
    | some id => return id
    | none => return mkIdent (← getUnusedUserName `hUnwrap)
  -- 1. Pair equality `(a, b) = (c, d)` produced after `ok.inj`
  if lhs.isAppOfArity ``Prod.mk 4 && rhs.isAppOfArity ``Prod.mk 4 then
    let i1 := mkIdent (← getUnusedUserName `hFst)
    let i2 := mkIdent (← getUnusedUserName `hSnd)
    if ← tryEvalTactic (← `(tactic| have ⟨$i1:ident, $i2:ident⟩ := Prod.mk.inj $hTerm)) then
      clearFVar fvarId
      if contIdent?.isNone then
        let _ ← tryEvalTactic (← `(tactic| subst $i1:ident))
        let _ ← tryEvalTactic (← `(tactic| subst $i2:ident))
      return true
    return false
  -- 2. Only inspect `lhs = ok r` or `lhs = Except.ok r`
  unless isOkHead rhs do
    return false
  let fnName := lhs.getAppFn.constName?
  match fnName with
  | some ``Aeneas.Std.bind | some ``Bind.bind | some ``Data.Coinductive.ITree.bind =>
    let saved ← saveState
    if ← tryEvalTactic (← `(tactic| have _hTmp := SorobanLeanAeneas.Tactics.unwrap_result_bind $hTerm)) then
      clearFVar fvarId
      let cId ← mkContIdent
      if ← tryEvalTactic (← `(tactic| rcases _hTmp with ⟨_, _, $cId:ident⟩)) then
        return true
      restoreState saved
    let saved2 ← saveState
    if ← tryEvalTactic (← `(tactic| have _hTmp := SorobanLeanAeneas.Tactics.unwrap_except_bind $hTerm)) then
      clearFVar fvarId
      let cId ← mkContIdent
      if ← tryEvalTactic (← `(tactic| rcases _hTmp with ⟨_, _, $cId:ident⟩)) then
        return true
      restoreState saved2
    return false
  | some ``Except.bind =>
    let saved ← saveState
    if ← tryEvalTactic (← `(tactic| have _hTmp := SorobanLeanAeneas.Tactics.unwrap_except_raw_bind $hTerm)) then
      clearFVar fvarId
      let cId ← mkContIdent
      if ← tryEvalTactic (← `(tactic| rcases _hTmp with ⟨_, _, $cId:ident⟩)) then
        return true
      restoreState saved
    return false
  | some ``Aeneas.Std.massert =>
    let pId := mkIdent (← getUnusedUserName `hAssert)
    if ← tryEvalTactic (← `(tactic|
        have ⟨$pId:ident, _hUnitEq⟩ := SorobanLeanAeneas.Tactics.unwrap_massert $hTerm)) then
      clearFVar fvarId
      let _ ← tryEvalTactic (← `(tactic| cases _hUnitEq))
      return true
    return false
  | some ``SorobanLeanAeneas.CrossContract.requireCond =>
    let pId := mkIdent (← getUnusedUserName `hCond)
    if ← tryEvalTactic (← `(tactic|
        have ⟨$pId:ident, _hUnitEq⟩ := SorobanLeanAeneas.Tactics.unwrap_requireCond $hTerm)) then
      clearFVar fvarId
      let _ ← tryEvalTactic (← `(tactic| cases _hUnitEq))
      return true
    return false
  | some ``Aeneas.Std.IScalar.tryMk =>
    let vId ← mkContIdent
    let saved ← saveState
    if ← tryEvalTactic (← `(tactic| have _hTmp := SorobanLeanAeneas.Tactics.unwrap_tryMk_i128 $hTerm)) then
      clearFVar fvarId
      if ← tryEvalTactic (← `(tactic| (have $vId:ident := _hTmp; clear _hTmp))) then
        return true
      restoreState saved
    return false
  | some ``HAdd.hAdd | some ``Add.add =>
    let vId ← mkContIdent
    let saved ← saveState
    if ← tryEvalTactic (← `(tactic| have _hTmp := SorobanLeanAeneas.Tactics.unwrap_i128_add $hTerm)) then
      clearFVar fvarId
      if ← tryEvalTactic (← `(tactic| (have $vId:ident := _hTmp; clear _hTmp))) then
        return true
      restoreState saved
    return false
  | some ``HSub.hSub | some ``Sub.sub =>
    let vId ← mkContIdent
    let saved ← saveState
    if ← tryEvalTactic (← `(tactic| have _hTmp := SorobanLeanAeneas.Tactics.unwrap_i128_sub $hTerm)) then
      clearFVar fvarId
      if ← tryEvalTactic (← `(tactic| (have $vId:ident := _hTmp; clear _hTmp))) then
        return true
      restoreState saved
    return false
  | some ``HMul.hMul | some ``Mul.mul =>
    let vId ← mkContIdent
    let saved ← saveState
    if ← tryEvalTactic (← `(tactic| have _hTmp := SorobanLeanAeneas.Tactics.unwrap_i128_mul $hTerm)) then
      clearFVar fvarId
      if ← tryEvalTactic (← `(tactic| (have $vId:ident := _hTmp; clear _hTmp))) then
        return true
      restoreState saved
    return false
  | some ``SorobanLeanAeneas.HostBridge.liftHost =>
    let vId ← mkContIdent
    let saved ← saveState
    if ← tryEvalTactic (← `(tactic| have _hTmp := SorobanLeanAeneas.Tactics.unwrap_liftHost_ok $hTerm)) then
      clearFVar fvarId
      if ← tryEvalTactic (← `(tactic| (have $vId:ident := _hTmp; clear _hTmp))) then
        return true
      restoreState saved
    return false
  | some ``SorobanLeanAeneas.HostBridge.liftStorageError =>
    let vId ← mkContIdent
    let saved ← saveState
    if ← tryEvalTactic (← `(tactic| have _hTmp := SorobanLeanAeneas.Tactics.unwrap_liftStorageError_ok $hTerm)) then
      clearFVar fvarId
      if ← tryEvalTactic (← `(tactic| (have $vId:ident := _hTmp; clear _hTmp))) then
        return true
      restoreState saved
    return false
  | some ``Aeneas.Std.Result.fail | some ``Data.Coinductive.ITree.vis =>
    return ← tryEvalTactic (← `(tactic|
      exact False.elim (SorobanLeanAeneas.Tactics.unwrap_fail_eq_ok $hTerm)))
  | some ``Except.error =>
    return ← tryEvalTactic (← `(tactic|
      exact False.elim (SorobanLeanAeneas.Tactics.unwrap_error_eq_ok $hTerm)))
  | some ``throw | some ``throwThe | some ``MonadExceptOf.throw =>
    return ← tryEvalTactic (← `(tactic|
      exact False.elim (SorobanLeanAeneas.Tactics.unwrap_throw_eq_ok $hTerm)))
  | some ``ite =>
    let tryIteLemma (lem : Name) : TacticM Bool := do
      let lemId := mkIdent lem
      let saved ← saveState
      if ← tryEvalTactic (← `(tactic| have _hTmp := $lemId $hTerm)) then
        clearFVar fvarId
        let cId ← mkContIdent
        if ← tryEvalTactic (← `(tactic| rcases _hTmp with ⟨_, $cId:ident⟩)) then
          return true
        restoreState saved
      return false
    if ← tryIteLemma ``SorobanLeanAeneas.Tactics.unwrap_ite_else_fail then return true
    if ← tryIteLemma ``SorobanLeanAeneas.Tactics.unwrap_ite_then_fail then return true
    if ← tryIteLemma ``SorobanLeanAeneas.Tactics.unwrap_ite_else_error then return true
    if ← tryIteLemma ``SorobanLeanAeneas.Tactics.unwrap_ite_then_error then return true
    if ← tryIteLemma ``SorobanLeanAeneas.Tactics.unwrap_ite_else_throw then return true
    if ← tryIteLemma ``SorobanLeanAeneas.Tactics.unwrap_ite_then_throw then return true
    -- General fallback if one branch of `if` simplifies to a dead `fail` / `.error`
    let args := lhs.getAppArgs
    if hSz : 1 < args.size then
      let condExpr := args[1]
      let condStx ← PrettyPrinter.delab condExpr
      let saved ← saveState
      try
        let cId ← mkContIdent
        evalTactic (← `(tactic| have _hIteCopy := $hTerm))
        clearFVar fvarId
        evalTactic (← `(tactic|
          by_cases hCond : $condStx <;>
            simp only [hCond, ↓reduceIte, Bind.bind, Except.bind,
              throw, throwThe, MonadExceptOf.throw, Aeneas.Std.Result.fail_eq_vis,
              reduceCtorEq] at _hIteCopy))
        if (← getGoals).length == 1 then
          evalTactic (← `(tactic| (have $cId:ident := _hIteCopy; clear _hIteCopy)))
          return true
        restoreState saved
      catch _ =>
        restoreState saved
    return false
  | some ``Aeneas.Std.Result.ok | some ``Data.Coinductive.ITree.ret =>
    let saved ← saveState
    if ← tryEvalTactic (← `(tactic| have _hTmp := SorobanLeanAeneas.Tactics.unwrap_ok_inj $hTerm)) then
      clearFVar fvarId
      let cId ← mkContIdent
      if ← tryEvalTactic (← `(tactic|
          (have $cId:ident := _hTmp;
           clear _hTmp;
           try (have ⟨_, _⟩ := Prod.mk.inj $cId; clear $cId)))) then
        if contIdent?.isNone then
          let _ ← tryEvalTactic (← `(tactic| subst $cId:ident))
        return true
      restoreState saved
    return false
  | some ``Except.ok =>
    let saved ← saveState
    if ← tryEvalTactic (← `(tactic| have _hTmp := SorobanLeanAeneas.Tactics.unwrap_except_ok_inj $hTerm)) then
      clearFVar fvarId
      let cId ← mkContIdent
      if ← tryEvalTactic (← `(tactic|
          (have $cId:ident := _hTmp;
           clear _hTmp;
           try (have ⟨_, _⟩ := Prod.mk.inj $cId; clear $cId)))) then
        if contIdent?.isNone then
          let _ ← tryEvalTactic (← `(tactic| subst $cId:ident))
        return true
      restoreState saved
    return false
  | some ``Pure.pure =>
    let saved ← saveState
    if ← tryEvalTactic (← `(tactic| have _hTmp := SorobanLeanAeneas.Tactics.unwrap_pure_result_inj $hTerm)) then
      clearFVar fvarId
      let cId ← mkContIdent
      if ← tryEvalTactic (← `(tactic|
          (have $cId:ident := _hTmp;
           clear _hTmp;
           try (have ⟨_, _⟩ := Prod.mk.inj $cId; clear $cId)))) then
        if contIdent?.isNone then
          let _ ← tryEvalTactic (← `(tactic| subst $cId:ident))
        return true
      restoreState saved
    let saved2 ← saveState
    if ← tryEvalTactic (← `(tactic| have _hTmp := SorobanLeanAeneas.Tactics.unwrap_pure_except_inj $hTerm)) then
      clearFVar fvarId
      let cId ← mkContIdent
      if ← tryEvalTactic (← `(tactic|
          (have $cId:ident := _hTmp;
           clear _hTmp;
           try (have ⟨_, _⟩ := Prod.mk.inj $cId; clear $cId)))) then
        if contIdent?.isNone then
          let _ ← tryEvalTactic (← `(tactic| subst $cId:ident))
        return true
      restoreState saved2
    return false
  | _ => return false

private def evalAeneasUnwrapStep (target? : Option Ident) : TacticM Unit := withMainContext do
  match target? with
  | some hIdent =>
    let lctx ← getLCtx
    let some ldecl := lctx.findFromUserName? hIdent.getId
      | throwErrorAt hIdent "unknown hypothesis '{hIdent.getId}'"
    let ty ← instantiateMVars ldecl.type
    let some (_, lhs, rhs) := ty.eq?
      | throwErrorAt hIdent "hypothesis '{hIdent.getId}' is not an equality"
    unless ← unwrapHypFVar ldecl.fvarId (some hIdent) lhs rhs do
      throwErrorAt hIdent "aeneas_unwrap_step: no unwrap rule matched '{hIdent.getId}'"
  | none =>
    let lctx ← getLCtx
    for ldecl in lctx do
      if ldecl.isImplementationDetail then
        continue
      let ty ← instantiateMVars ldecl.type
      let some (_, lhs, rhs) := ty.eq? | continue
      if ← unwrapHypFVar ldecl.fvarId none lhs rhs then
        return
    throwError "aeneas_unwrap_step: no matching monadic `= ok _` hypothesis found"

/-- Single step of Aeneas/Soroban monadic unwrap on a target hypothesis or the first
matching hypothesis in the local context. -/
elab "aeneas_unwrap_step" : tactic => evalAeneasUnwrapStep none
elab "aeneas_unwrap_step" "at" h:ident : tactic => evalAeneasUnwrapStep (some h)

/-- Repeatedly applies `aeneas_unwrap_step` to decompose monadic `do`/`Bind.bind` chains,
extract `massert` and `requireCond` guards, prune dead `fail`/`error` branches, unpack
`IScalar.tryMk .I128` and `I128` checked operations, and inject `ok.injEq`. -/
elab "aeneas_unwrap" : tactic => do
  evalTactic (← `(tactic| repeat aeneas_unwrap_step))
elab "aeneas_unwrap" "at" h:ident : tactic => do
  evalTactic (← `(tactic| repeat (aeneas_unwrap_step at $h)))

/-! ## 2. Rollback & Rejection Automation (`soroban_rollback`) -/

@[simp] theorem except_error_bind {ε α β : Type _} (e : ε) (k : α → Except ε β) :
    (Except.error e >>= k) = Except.error e := rfl

@[simp] theorem except_ok_bind {ε α β : Type _} (a : α) (k : α → Except ε β) :
    (Except.ok a >>= k) = k a := rfl

@[simp] theorem except_throw_eq {ε α : Type _} (e : ε) :
    (throw e : Except ε α) = Except.error e := rfl

@[simp] theorem result_fail_bind {α β : Type _} (e : Error) (k : α → Result β) :
    (Result.fail e >>= k) = Result.fail e := by
  simp

@[simp] theorem result_ok_bind {α β : Type _} (a : α) (k : α → Result β) :
    (Result.ok a >>= k) = k a := by
  simp

theorem runAtomic_snd_of_fail {α β : Type _} {fn : EnvState → α → Result (β × EnvState)}
    {env : EnvState} {arg : α} {e : Error} (h : fn env arg = .fail e) :
    (HostBridge.runAtomic fn env arg).2 = env := by
  rw [HostBridge.runAtomic_fail_rolls_back h]

theorem ledgerRunAtomic_snd_of_error {α β : Type}
    {invoke : LedgerState.State → α → Except HostError (β × LedgerState.State)}
    {st : LedgerState.State} {req : α} {err : HostError}
    (h : invoke st req = .error err) :
    (LedgerState.runAtomic invoke st req).2 = st := by
  rw [LedgerState.runAtomic_error h]

elab "soroban_split_any" : tactic => withMainContext do
  let g ← getMainGoal
  if let some gs ← Lean.Meta.splitTarget? g then
    replaceMainGoal gs
    return
  let lctx ← getLCtx
  for ldecl in lctx do
    if ldecl.isImplementationDetail then
      continue
    if let some gs ← Lean.Meta.splitLocalDecl? g ldecl.fvarId then
      replaceMainGoal gs
      return
  throwError "soroban_split_any: nothing to split"

/-- Discharges rollback and rejection obligations (`flow = .error _`, `flow = fail _`,
`match flow with | .error _ => True | .ok _ => False`, `HostBridge.runAtomic ... = (_, st)`,
`LedgerState.runAtomic ... = (_, st)`) using monadic bind simplification, provided failure
hypotheses/definitions, and dead-branch elimination. -/
syntax "soroban_rollback" : tactic
syntax "soroban_rollback" "at" ident : tactic
syntax "soroban_rollback" "[" Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| soroban_rollback at $_h:ident) => `(tactic| soroban_rollback)
  | `(tactic| soroban_rollback) =>
    `(tactic|
      (try apply SorobanLeanAeneas.HostBridge.runAtomic_fail_rolls_back
       try apply SorobanLean.Host.LedgerState.runAtomic_error
       try simp_all [SorobanLeanAeneas.HostBridge.runAtomic,
         SorobanLean.Host.LedgerState.runAtomic,
         SorobanLean.Host.Transaction.step,
         Aeneas.Std.Result.match.fail, Aeneas.Std.Result.match.ok,
         SorobanLeanAeneas.HostBridge.liftHost,
         SorobanLeanAeneas.HostBridge.liftStorageError,
         SorobanLeanAeneas.HostBridge.liftHostOutcome,
         SorobanLeanAeneas.HostBridge.liftHostRecoverable,
         SorobanLeanAeneas.CrossContract.requireCond,
         Aeneas.Std.massert,
         Bind.bind, Except.bind,
         Pure.pure, Except.pure, Except.map, Except.mapError,
         throw, throwThe, MonadExceptOf.throw]
       try (repeat' (soroban_split_any <;>
         try simp_all [SorobanLeanAeneas.HostBridge.runAtomic,
           SorobanLean.Host.LedgerState.runAtomic,
           SorobanLean.Host.Transaction.step,
           Aeneas.Std.Result.match.fail, Aeneas.Std.Result.match.ok,
           SorobanLeanAeneas.HostBridge.liftHost,
           SorobanLeanAeneas.HostBridge.liftStorageError,
           SorobanLeanAeneas.CrossContract.requireCond,
           Aeneas.Std.massert,
           Bind.bind, Except.bind,
           Pure.pure, Except.pure, Except.map, Except.mapError,
           throw, throwThe, MonadExceptOf.throw]))
       all_goals try omega
       all_goals try decide))
  | `(tactic| soroban_rollback [$args,*]) =>
    `(tactic|
      (try apply SorobanLeanAeneas.HostBridge.runAtomic_fail_rolls_back
       try apply SorobanLean.Host.LedgerState.runAtomic_error
       try simp_all [SorobanLeanAeneas.HostBridge.runAtomic,
         SorobanLean.Host.LedgerState.runAtomic,
         SorobanLean.Host.Transaction.step,
         Aeneas.Std.Result.match.fail, Aeneas.Std.Result.match.ok,
         SorobanLeanAeneas.HostBridge.liftHost,
         SorobanLeanAeneas.HostBridge.liftStorageError,
         SorobanLeanAeneas.HostBridge.liftHostOutcome,
         SorobanLeanAeneas.HostBridge.liftHostRecoverable,
         SorobanLeanAeneas.CrossContract.requireCond,
         Aeneas.Std.massert,
         Bind.bind, Except.bind,
         Pure.pure, Except.pure, Except.map, Except.mapError,
         throw, throwThe, MonadExceptOf.throw, $args,*]
       try (repeat' (soroban_split_any <;>
         try simp_all [SorobanLeanAeneas.HostBridge.runAtomic,
           SorobanLean.Host.LedgerState.runAtomic,
           SorobanLean.Host.Transaction.step,
           Aeneas.Std.Result.match.fail, Aeneas.Std.Result.match.ok,
           SorobanLeanAeneas.HostBridge.liftHost,
           SorobanLeanAeneas.HostBridge.liftStorageError,
           SorobanLeanAeneas.CrossContract.requireCond,
           Aeneas.Std.massert,
           Bind.bind, Except.bind,
           Pure.pure, Except.pure, Except.map, Except.mapError,
           throw, throwThe, MonadExceptOf.throw, $args,*]))
       all_goals try omega
       all_goals try decide))

/-! ## 3. Storage-Slot Non-Aliasing & Frame Preservation (`soroban_frame`) -/

theorem storageGet_frame_of_storageSet
    {K₁ V₁ E₁ K₂ V₂ E₂ : Type}
    {env next : EnvState}
    {durW durR : SorobanLean.Host.Storage.Durability}
    {codecW : Storage.Codec K₁ RuntimeVal V₁ RuntimeVal E₁}
    {codecR : Storage.Codec K₂ RuntimeVal V₂ RuntimeVal E₂}
    {keyW : K₁} {valW : V₁} {keyR : K₂}
    (hSet : HostBridge.storageSet env durW codecW keyW valW = ok next)
    (hNe : env.ctx.storage.slot durR (codecR.encodeKey keyR) ≠
           env.ctx.storage.slot durW (codecW.encodeKey keyW)) :
    HostBridge.storageGet next durR codecR keyR =
      HostBridge.storageGet env durR codecR keyR :=
  HostBridge.storageGet_congr_slot
    (congrArg LedgerState.Context.storage (HostBridge.storageSet_preserves_ctx hSet))
    (HostBridge.storageSet_preserves_other_slots hSet _ hNe)

theorem storageGet_frame_of_storageRemove
    {K₁ V₁ E₁ K₂ V₂ E₂ : Type}
    {env next : EnvState}
    {durW durR : SorobanLean.Host.Storage.Durability}
    {codecW : Storage.Codec K₁ RuntimeVal V₁ RuntimeVal E₁}
    {codecR : Storage.Codec K₂ RuntimeVal V₂ RuntimeVal E₂}
    {keyW : K₁} {keyR : K₂}
    (hRem : HostBridge.storageRemove env durW codecW keyW = ok next)
    (hNe : env.ctx.storage.slot durR (codecR.encodeKey keyR) ≠
           env.ctx.storage.slot durW (codecW.encodeKey keyW)) :
    HostBridge.storageGet next durR codecR keyR =
      HostBridge.storageGet env durR codecR keyR :=
  HostBridge.storageGet_congr_slot
    (congrArg LedgerState.Context.storage (HostBridge.storageRemove_preserves_ctx hRem))
    (HostBridge.storageRemove_preserves_other_slots hRem _ hNe)

theorem storageGet_frame_of_requireAuth
    {K V E : Type}
    {env next : EnvState} {who : StellarAsset.Address}
    {durR : SorobanLean.Host.Storage.Durability}
    {codecR : Storage.Codec K RuntimeVal V RuntimeVal E} {keyR : K}
    (hAuth : HostBridge.requireAuth env who = ok next)
    (hNonTemp : durR ≠ .temporary) :
    HostBridge.storageGet next durR codecR keyR =
      HostBridge.storageGet env durR codecR keyR :=
  HostBridge.storageGet_congr_slot
    (congrArg LedgerState.Context.storage (HostBridge.requireAuth_preserves_ctx hAuth))
    (HostBridge.requireAuth_preserves_non_temp_slots hAuth _ (by
      simpa [SorobanLean.Host.Storage.Context.slot] using hNonTemp))

theorem storageGet_frame_of_requireAuthForArgs
    {K V E : Type}
    {env next : EnvState} {who : StellarAsset.Address} {args : List RuntimeVal}
    {durR : SorobanLean.Host.Storage.Durability}
    {codecR : Storage.Codec K RuntimeVal V RuntimeVal E} {keyR : K}
    (hAuth : HostBridge.requireAuthForArgs env who args = ok next)
    (hNonTemp : durR ≠ .temporary) :
    HostBridge.storageGet next durR codecR keyR =
      HostBridge.storageGet env durR codecR keyR :=
  HostBridge.storageGet_congr_slot
    (congrArg LedgerState.Context.storage (HostBridge.requireAuthForArgs_preserves_ctx hAuth))
    ((HostBridge.requireAuthForArgs_preserves_non_nonce_slots_and_events hAuth).2 _ fun k hEq =>
      hNonTemp (by
        have hDur := congrArg SorobanLean.Host.Storage.Slot.durability hEq
        simpa [SorobanLean.Host.Storage.Context.slot, LedgerState.nonceSlot_durability] using hDur))

theorem storageGet_frame_of_sacTransfer
    {K V E : Type}
    {env next : EnvState} {sender dest : StellarAsset.Address} {amt : Int}
    {durR : SorobanLean.Host.Storage.Durability}
    {codecR : Storage.Codec K RuntimeVal V RuntimeVal E} {keyR : K}
    (hTr : HostBridge.sacTransfer env sender dest amt = ok next)
    (hNonTemp : durR ≠ .temporary)
    (hOutside : ∀ owner,
      env.ctx.storage.slot durR (codecR.encodeKey keyR) ≠
        env.ctx.storage.slot .persistent (SacContractBalance.key owner)) :
    HostBridge.storageGet next durR codecR keyR =
      HostBridge.storageGet env durR codecR keyR :=
  HostBridge.storageGet_congr_slot
    (congrArg LedgerState.Context.storage (HostBridge.sacTransfer_preserves_ctx hTr))
    (HostBridge.sacTransfer_preserves_persistent_other_slots hTr _
      (by simpa [SorobanLean.Host.Storage.Context.slot] using hNonTemp) hOutside)

theorem storageGet_frame_of_tokenBalance
    {K V E : Type}
    {env next : EnvState} {acct : StellarAsset.Address} {bal : Int}
    {durR : SorobanLean.Host.Storage.Durability}
    {codecR : Storage.Codec K RuntimeVal V RuntimeVal E} {keyR : K}
    (hBal : HostBridge.tokenBalance env acct = ok (bal, next))
    (hOutside : ∀ owner,
      env.ctx.storage.slot durR (codecR.encodeKey keyR) ≠
        env.ctx.storage.slot .persistent (SacContractBalance.key owner)) :
    HostBridge.storageGet next durR codecR keyR =
      HostBridge.storageGet env durR codecR keyR :=
  HostBridge.storageGet_congr_slot
    (congrArg LedgerState.Context.storage (HostBridge.tokenBalance_preserves_ctx hBal))
    (HostBridge.tokenBalance_preserves_other_slots hBal _ hOutside)

theorem valueAt_updateSlot_other
    {ContractId Key Value : Type} [DecidableEq ContractId] [DecidableEq Key]
    (store : SorobanLean.Host.Storage.State ContractId Key Value)
    (slot other : SorobanLean.Host.Storage.Slot ContractId Key)
    (entry : Option (SorobanLean.Host.Storage.Entry Value))
    (hNe : other ≠ slot) :
    SorobanLean.Host.Storage.valueAt (SorobanLean.Host.Storage.updateSlot store slot entry) other =
      SorobanLean.Host.Storage.valueAt store other := by
  simp [SorobanLean.Host.Storage.valueAt, SorobanLean.Host.Storage.update_slot_other store slot other entry hNe]

/-- Searches local context for a contradicted decidable ground equality (such as
`"TagA".toByteArray = "TagB".toByteArray` or `1#256 = 2#256`) and closes the goal via `decide`. -/
private def closeByDecidableFalseHyp : TacticM Bool := withMainContext do
  let lctx ← getLCtx
  for ldecl in lctx do
    if ldecl.isImplementationDetail then
      continue
    let ty ← instantiateMVars ldecl.type
    unless ty.eq?.isSome do continue
    let hTerm ← Lean.Elab.Term.exprToSyntax ldecl.toExpr
    if ← tryEvalTactic (← `(tactic| exact absurd $hTerm (by decide))) then
      return true
  return false

/-- Applies known `HostBridge` frame lemmas from hypotheses in the local context when the goal
is `HostBridge.storageGet ... = HostBridge.storageGet ...` or `next.state.store _ = env.state.store _`. -/
private def applyHostFrameStep : TacticM Bool := withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let some (_, tgtLhs, _) := tgt.eq? | return false
  let tgtHead := tgtLhs.getAppFn.constName?
  let isStorageGetGoal := tgtHead == some ``SorobanLeanAeneas.HostBridge.storageGet
  let lctx ← getLCtx
  for ldecl in lctx do
    if ldecl.isImplementationDetail then
      continue
    let ty ← instantiateMVars ldecl.type
    let some (_, lhs, _) := ty.eq? | continue
    let hTerm ← Lean.Elab.Term.exprToSyntax ldecl.toExpr
    match lhs.getAppFn.constName? with
    | some ``SorobanLeanAeneas.HostBridge.storageSet =>
      if isStorageGetGoal then
        if ← tryEvalTactic (← `(tactic| apply SorobanLeanAeneas.Tactics.storageGet_frame_of_storageSet $hTerm)) then
          return true
      else
        if ← tryEvalTactic (← `(tactic| apply SorobanLeanAeneas.HostBridge.storageSet_preserves_other_slots $hTerm)) then
          return true
    | some ``SorobanLeanAeneas.HostBridge.storageRemove =>
      if isStorageGetGoal then
        if ← tryEvalTactic (← `(tactic| apply SorobanLeanAeneas.Tactics.storageGet_frame_of_storageRemove $hTerm)) then
          return true
      else
        if ← tryEvalTactic (← `(tactic| apply SorobanLeanAeneas.HostBridge.storageRemove_preserves_other_slots $hTerm)) then
          return true
    | some ``SorobanLeanAeneas.HostBridge.requireAuth =>
      if isStorageGetGoal then
        if ← tryEvalTactic (← `(tactic| apply SorobanLeanAeneas.Tactics.storageGet_frame_of_requireAuth $hTerm)) then
          return true
      else
        if ← tryEvalTactic (← `(tactic| apply SorobanLeanAeneas.HostBridge.requireAuth_preserves_non_temp_slots $hTerm)) then
          return true
    | some ``SorobanLeanAeneas.HostBridge.requireAuthForArgs =>
      if isStorageGetGoal then
        if ← tryEvalTactic (← `(tactic| apply SorobanLeanAeneas.Tactics.storageGet_frame_of_requireAuthForArgs $hTerm)) then
          return true
    | some ``SorobanLeanAeneas.HostBridge.emitEvent =>
      if isStorageGetGoal then
        if ← tryEvalTactic (← `(tactic| exact SorobanLeanAeneas.HostBridge.storageGet_after_emitEvent $hTerm)) then
          return true
    | some ``SorobanLeanAeneas.HostBridge.sacTransfer =>
      if isStorageGetGoal then
        if ← tryEvalTactic (← `(tactic| apply SorobanLeanAeneas.Tactics.storageGet_frame_of_sacTransfer $hTerm)) then
          return true
    | some ``SorobanLeanAeneas.HostBridge.tokenBalance =>
      if isStorageGetGoal then
        if ← tryEvalTactic (← `(tactic| apply SorobanLeanAeneas.Tactics.storageGet_frame_of_tokenBalance $hTerm)) then
          return true
    | some ``SorobanLeanAeneas.CrossContract.storageSetOn =>
      if !isStorageGetGoal then
        if ← tryEvalTactic (← `(tactic| apply SorobanLeanAeneas.CrossContract.storageSetOn_preserves_other_slots $hTerm)) then
          return true
    | some ``SorobanLeanAeneas.CrossContract.storageRemoveOn =>
      if !isStorageGetGoal then
        if ← tryEvalTactic (← `(tactic| apply SorobanLeanAeneas.CrossContract.storageRemoveOn_preserves_other_slots $hTerm)) then
          return true
    | _ => pure ()
  if isStorageGetGoal then
    if ← tryEvalTactic (← `(tactic| apply SorobanLeanAeneas.HostBridge.storageGet_congr_slot)) then
      return true
  return false

private partial def splitConjHyps : TacticM Unit := withMainContext do
  if (← getGoals).isEmpty then return
  let lctx ← getLCtx
  for ldecl in lctx do
    if ldecl.isImplementationDetail then
      continue
    let ty ← instantiateMVars ldecl.type
    let args := ty.getAppArgs
    if ty.isAppOfArity ``And 2 then
      let p1 ← mkAppM ``And.left #[ldecl.toExpr]
      let p2 ← mkAppM ``And.right #[ldecl.toExpr]
      let g ← getMainGoal
      let g ← g.assert `hConjL args[0]! p1
      let g ← g.assert `hConjR args[1]! p2
      let (_, g) ← g.introNP 2
      let g ← g.tryClear ldecl.fvarId
      replaceMainGoal [g]
      splitConjHyps
      return

elab "soroban_frame_close_hyps" : tactic => do
  splitConjHyps
  if (← getGoals).isEmpty then return
  let _ ← closeByDecidableFalseHyp

elab "soroban_frame_apply_host" : tactic => do
  let _ ← applyHostFrameStep

/-- Discharges storage-slot non-aliasing (`slot1 ≠ slot2`), `Storage.updateSlot` non-interference,
and `HostBridge.storageGet` / store frame-preservation obligations. -/
syntax "soroban_frame" : tactic
syntax "soroban_frame" "[" Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| soroban_frame) =>
    `(tactic|
      (try soroban_frame_apply_host
       repeat' (first
         | done
         | apply SorobanLeanAeneas.Tactics.valueAt_updateSlot_other
         | apply SorobanLean.Host.Storage.update_slot_other
         | (intro _hSlotEq
            simp_all [SorobanLean.Host.Storage.Context.slot,
              SorobanLean.Host.SacContractBalance.key,
              SorobanLean.Host.LedgerState.nonceSlot,
              SorobanLean.Host.LedgerState.nonceKeyVal,
              SorobanLean.Host.LedgerState.Context.contractId,
              SorobanLean.Host.SacMetadata.assetKey,
              SorobanLean.Host.SacMetadata.metadataKey,
              SorobanLean.Host.SacMetadata.adminKey,
              SorobanLean.Host.SacMetadata.symbolValue,
              SorobanLean.Host.ContractTtl.slot,
              SorobanLeanAeneas.CrossContract.withContractCtx,
              SorobanLeanAeneas.CrossContract.withContractEnv]
            try soroban_frame_close_hyps
            try decide
            try omega)
         | (simp_all [SorobanLean.Host.Storage.Context.slot,
              SorobanLean.Host.Storage.updateSlot,
              SorobanLean.Host.Storage.valueAt,
              SorobanLean.Host.SacContractBalance.key,
              SorobanLean.Host.LedgerState.nonceSlot,
              SorobanLean.Host.LedgerState.nonceKeyVal,
              SorobanLean.Host.LedgerState.Context.contractId,
              SorobanLean.Host.SacMetadata.assetKey,
              SorobanLean.Host.SacMetadata.metadataKey,
              SorobanLean.Host.SacMetadata.adminKey,
              SorobanLean.Host.SacMetadata.symbolValue,
              SorobanLean.Host.ContractTtl.slot,
              SorobanLeanAeneas.CrossContract.withContractCtx,
              SorobanLeanAeneas.CrossContract.withContractEnv]
            try soroban_frame_close_hyps
            try decide
            try omega))))
  | `(tactic| soroban_frame [$args,*]) =>
    `(tactic|
      (try soroban_frame_apply_host
       repeat' (first
         | done
         | apply SorobanLeanAeneas.Tactics.valueAt_updateSlot_other
         | apply SorobanLean.Host.Storage.update_slot_other
         | (intro _hSlotEq
            simp_all [SorobanLean.Host.Storage.Context.slot,
              SorobanLean.Host.SacContractBalance.key,
              SorobanLean.Host.LedgerState.nonceSlot,
              SorobanLean.Host.LedgerState.nonceKeyVal,
              SorobanLean.Host.LedgerState.Context.contractId,
              SorobanLean.Host.SacMetadata.assetKey,
              SorobanLean.Host.SacMetadata.metadataKey,
              SorobanLean.Host.SacMetadata.adminKey,
              SorobanLean.Host.SacMetadata.symbolValue,
              SorobanLean.Host.ContractTtl.slot,
              SorobanLeanAeneas.CrossContract.withContractCtx,
              SorobanLeanAeneas.CrossContract.withContractEnv, $args,*]
            try soroban_frame_close_hyps
            try decide
            try omega)
         | (simp_all [SorobanLean.Host.Storage.Context.slot,
              SorobanLean.Host.Storage.updateSlot,
              SorobanLean.Host.Storage.valueAt,
              SorobanLean.Host.SacContractBalance.key,
              SorobanLean.Host.LedgerState.nonceSlot,
              SorobanLean.Host.LedgerState.nonceKeyVal,
              SorobanLean.Host.LedgerState.Context.contractId,
              SorobanLean.Host.SacMetadata.assetKey,
              SorobanLean.Host.SacMetadata.metadataKey,
              SorobanLean.Host.SacMetadata.adminKey,
              SorobanLean.Host.SacMetadata.symbolValue,
              SorobanLean.Host.ContractTtl.slot,
              SorobanLeanAeneas.CrossContract.withContractCtx,
              SorobanLeanAeneas.CrossContract.withContractEnv, $args,*]
            try soroban_frame_close_hyps
            try decide
            try omega))))

/-! ## 4. Concrete Non-Vacuity Witness Automation (`soroban_witness`) -/

private def tryPermissiveCtxStep : TacticM Bool := withMainContext do
  let lctx ← getLCtx
  for ldecl in lctx do
    if ldecl.isImplementationDetail || !ldecl.userName.isAtomic || ldecl.userName.hasMacroScopes then
      continue
    let hIdent := mkIdent ldecl.userName
    if ← tryEvalTactic (← `(tactic| exact SorobanLeanAeneas.ConcreteWitness.PermissiveCtx.withContract $hIdent _)) then
      return true
    if ← tryEvalTactic (← `(tactic| exact $hIdent)) then
      return true
  let tgt ← instantiateMVars (← getMainTarget)
  if tgt.isAppOfArity ``SorobanLeanAeneas.ConcreteWitness.PermissiveCtx 3 then
    if ← tryEvalTactic (← `(tactic| refine ⟨?_, ?_, ?_, ?_⟩)) then
      return true
  return false

elab "soroban_witness_ctx_step" : tactic => do
  let _ ← tryPermissiveCtxStep

/-- Discharges concrete non-vacuity witness side-conditions (`SacContractBalance.Fits`,
`PermissiveCtx.withContract`, concrete `PermissiveCtx`, `BitVec`/`UInt32`/`Int` bounds,
list membership `owner ∈ parties`, `parties.Nodup`, and distinct concrete contract IDs). -/
syntax "soroban_witness" : tactic
syntax "soroban_witness" "[" Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| soroban_witness) =>
    `(tactic|
      (try decide
       try soroban_witness_ctx_step
       all_goals
         try simp only [SorobanLean.Host.SacContractBalance.Fits,
           SorobanLeanAeneas.ConcreteWitness.updateBal,
           SorobanLeanAeneas.CrossContract.withContractCtx,
           SorobanLeanAeneas.CrossContract.withContractEnv,
           SorobanLean.Host.LedgerState.Context.contractId,
           SorobanLeanAeneas.I256.InRange, SorobanLeanAeneas.I256.MIN, SorobanLeanAeneas.I256.MAX,
           SorobanLeanAeneas.U256.InRange, SorobanLeanAeneas.U256.MAX,
           SorobanLean.Host.Math.minI256, SorobanLean.Host.Math.maxI256Exclusive,
           List.mem_cons, List.not_mem_nil, List.nodup_cons, List.nodup_nil,
           or_false, false_or] at *
         try decide
         try (intro _slot; rfl)
         try omega
         try simp_all))
  | `(tactic| soroban_witness [$args,*]) =>
    `(tactic|
      (try simp only [$args,*] at *
       try decide
       try soroban_witness_ctx_step
       all_goals
         try simp only [SorobanLean.Host.SacContractBalance.Fits,
           SorobanLeanAeneas.ConcreteWitness.updateBal,
           SorobanLeanAeneas.CrossContract.withContractCtx,
           SorobanLeanAeneas.CrossContract.withContractEnv,
           SorobanLean.Host.LedgerState.Context.contractId,
           SorobanLeanAeneas.I256.InRange, SorobanLeanAeneas.I256.MIN, SorobanLeanAeneas.I256.MAX,
           SorobanLeanAeneas.U256.InRange, SorobanLeanAeneas.U256.MAX,
           SorobanLean.Host.Math.minI256, SorobanLean.Host.Math.maxI256Exclusive,
           List.mem_cons, List.not_mem_nil, List.nodup_cons, List.nodup_nil,
           or_false, false_or, $args,*] at *
         try decide
         try (intro _slot; simp only [$args,*]; rfl)
         try omega
         try simp_all [$args,*]))

/-! ## 5. Self-Contained Verification Suite for All 4 Domain Tactics -/

section VerificationTests

/-! ### 5.1 `aeneas_unwrap_step` and `aeneas_unwrap` Verification -/

private def sampleAeneasDeposit (bal amt cap : Std.I128) (paused : Bool) : Result Std.I128 := do
  if paused then
    fail .panic
  else
    pure ()
  massert (0 < amt.val)
  let nextBal ← bal + amt
  let capped ← if nextBal.val ≤ cap.val then IScalar.tryMk .I128 nextBal.val else fail .panic
  ok capped

theorem test_aeneas_unwrap_full (bal amt cap out : Std.I128) (paused : Bool)
    (h : sampleAeneasDeposit bal amt cap paused = ok out) :
    paused = false ∧ 0 < amt.val ∧ out.val = bal.val + amt.val ∧ out.val ≤ cap.val := by
  unfold sampleAeneasDeposit at h
  aeneas_unwrap
  refine ⟨?_, by omega, by omega, by omega⟩
  cases paused <;> simp_all

theorem test_aeneas_unwrap_step_single (x y z : Std.I128)
    (h : (do let s ← x + y; massert (0 ≤ s.val); ok s) = ok z) :
    0 ≤ z.val ∧ z.val = x.val + y.val := by
  aeneas_unwrap_step at h
  aeneas_unwrap
  omega

private def sampleHostGuardedWrite
    (codec : Storage.Codec Nat RuntimeVal Int RuntimeVal HostError)
    (caller : StellarAsset.Address) (env : EnvState) (k : Nat) (v : Int) :
    Result (Int × EnvState) := do
  let env1 ← HostBridge.requireAuth env caller
  if v < 0 then fail .panic else ok ()
  let env2 ← HostBridge.storageSet env1 .persistent codec k v
  ok (v, env2)

theorem test_aeneas_unwrap_host_flow
    (codec : Storage.Codec Nat RuntimeVal Int RuntimeVal HostError)
    (caller : StellarAsset.Address) (env finalEnv : EnvState) (k : Nat) (v out : Int)
    (h : sampleHostGuardedWrite codec caller env k v = ok (out, finalEnv)) :
    0 ≤ v ∧ out = v ∧ finalEnv.ctx = env.ctx := by
  unfold sampleHostGuardedWrite at h
  aeneas_unwrap
  have hCtx1 := HostBridge.requireAuth_preserves_ctx ‹HostBridge.requireAuth env caller = ok _›
  have hCtx2 := HostBridge.storageSet_preserves_ctx ‹HostBridge.storageSet _ .persistent codec k v = ok _›
  exact ⟨by omega, by omega, by simp_all⟩

/-! ### 5.2 `soroban_rollback` Verification -/

private def sampleExceptWithdraw (paused : Bool) (bal amt : Int) : Except HostError Int := do
  if paused then
    throw (.contractError 10)
  if amt ≤ 0 then
    throw (.contractError 11)
  if bal < amt then
    throw (.contractError 12)
  return (bal - amt)

theorem test_soroban_rollback_except_paused (bal amt : Int) :
    sampleExceptWithdraw true bal amt = .error (.contractError 10) := by
  soroban_rollback [sampleExceptWithdraw]

theorem test_soroban_rollback_except_insufficient (paused : Bool) (bal amt : Int)
    (hBal : bal < amt) :
    match sampleExceptWithdraw paused bal amt with
    | .error _ => True
    | .ok _ => False := by
  soroban_rollback [sampleExceptWithdraw, hBal]

theorem test_soroban_rollback_result_fail (bal amt cap : Std.I128)
    (hNeg : amt.val ≤ 0) :
    sampleAeneasDeposit bal amt cap false = fail .assertionFailure := by
  soroban_rollback [sampleAeneasDeposit, hNeg]

theorem test_soroban_rollback_runAtomic_unauthorized
    (codec : Storage.Codec Nat RuntimeVal Int RuntimeVal HostError)
    (caller : SourceAccountAuth.Account) (env : EnvState) (k : Nat) (v : Int)
    (hNoSigned : env.state.signedAuthorization = none)
    (hFrames : env.state.auth.frames ≠ [])
    (hWrong : caller ≠ env.state.auth.source) :
    HostBridge.runAtomic
      (fun e (kv : Nat × Int) => sampleHostGuardedWrite codec (.account caller) e kv.1 kv.2)
      env (k, v) = (.fail .panic, env) := by
  have hAuth := HostBridge.requireAuth_source_wrong_account (env := env)
    hNoSigned hFrames hWrong
  soroban_rollback [sampleHostGuardedWrite, hAuth]

/-! ### 5.3 `soroban_frame` Verification -/

private def testPositionCodec : Storage.Codec Nat RuntimeVal Int RuntimeVal HostError where
  encodeKey id := .vector [.symbol "Position".toUTF8, .u64 (BitVec.ofNat 64 id)]
  encodeValue v := .int128 .signed (BitVec.ofInt 128 v)
  decodeValue
    | .int128 .signed raw => .ok raw.toInt
    | _ => .error HostError.unexpectedType

private def testConfigCodec : Storage.Codec Nat RuntimeVal Int RuntimeVal HostError where
  encodeKey id := .vector [.symbol "Config".toUTF8, .u64 (BitVec.ofNat 64 id)]
  encodeValue v := .int128 .signed (BitVec.ofInt 128 v)
  decodeValue
    | .int128 .signed raw => .ok raw.toInt
    | _ => .error HostError.unexpectedType

theorem test_soroban_frame_distinct_durabilities (cid : Auth.ContractId) (k1 k2 : RuntimeVal) :
    (⟨cid, .instance, k1⟩ : Storage.Slot Auth.ContractId RuntimeVal) ≠
      ⟨cid, .persistent, k2⟩ := by
  soroban_frame

theorem test_soroban_frame_distinct_contracts (c1 c2 : Auth.ContractId)
    (d1 d2 : Storage.Durability) (k1 k2 : RuntimeVal) (hNe : c1 ≠ c2) :
    (⟨c1, d1, k1⟩ : Storage.Slot Auth.ContractId RuntimeVal) ≠ ⟨c2, d2, k2⟩ := by
  soroban_frame

theorem test_soroban_frame_distinct_symbol_tags (cid : Auth.ContractId) (id1 id2 : Nat) :
    (⟨cid, .persistent, testPositionCodec.encodeKey id1⟩ : Storage.Slot Auth.ContractId RuntimeVal) ≠
      ⟨cid, .persistent, testConfigCodec.encodeKey id2⟩ := by
  soroban_frame [testPositionCodec, testConfigCodec]

theorem test_soroban_frame_vs_sac_nonce_exec (cid : Auth.ContractId) (id : Nat)
    (owner : Auth.ContractId) (nkey : AuthNonce.Key) (ref : ByteArray) :
    (⟨cid, .persistent, testPositionCodec.encodeKey id⟩ : Storage.Slot Auth.ContractId RuntimeVal) ≠
      ⟨cid, .persistent, SacContractBalance.key owner⟩ ∧
    (⟨cid, .persistent, testPositionCodec.encodeKey id⟩ : Storage.Slot Auth.ContractId RuntimeVal) ≠
      LedgerState.nonceSlot nkey ∧
    (⟨cid, .persistent, testPositionCodec.encodeKey id⟩ : Storage.Slot Auth.ContractId RuntimeVal) ≠
      ⟨cid, .persistent, .executableTag ref⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;> soroban_frame [testPositionCodec]

theorem test_soroban_frame_updateSlot_noninterference
    (store : LedgerState.Store) (cid : Auth.ContractId) (id1 id2 : Nat)
    (entry : Option (Storage.Entry RuntimeVal)) :
    Storage.updateSlot store ⟨cid, .persistent, testPositionCodec.encodeKey id1⟩ entry
      ⟨cid, .persistent, testConfigCodec.encodeKey id2⟩ =
    store ⟨cid, .persistent, testConfigCodec.encodeKey id2⟩ := by
  soroban_frame [testPositionCodec, testConfigCodec]

theorem test_soroban_frame_storageGet_across_set_and_auth
    (env0 env1 env2 : EnvState) (who : StellarAsset.Address)
    (idPos idCfg : Nat) (valPos : Int)
    (hAuth : HostBridge.requireAuth env0 who = ok env1)
    (hSet : HostBridge.storageSet env1 .persistent testPositionCodec idPos valPos = ok env2) :
    HostBridge.storageGet env2 .persistent testConfigCodec idCfg =
      HostBridge.storageGet env0 .persistent testConfigCodec idCfg := by
  have h1 : HostBridge.storageGet env2 .persistent testConfigCodec idCfg =
      HostBridge.storageGet env1 .persistent testConfigCodec idCfg := by
    soroban_frame [testPositionCodec, testConfigCodec]
  have h2 : HostBridge.storageGet env1 .persistent testConfigCodec idCfg =
      HostBridge.storageGet env0 .persistent testConfigCodec idCfg := by
    soroban_frame
  exact h1.trans h2

/-! ### 5.4 `soroban_witness` Verification -/

private def wTestTok : Auth.ContractId := 77#256
private def wTestVault : Auth.ContractId := 11#256
private def wTestUser : Auth.ContractId := 22#256

private def wTestCtx : LedgerState.Context :=
  { storage := { currentContract := wTestTok, footprint := fun _ => some .readWrite,
                 temporaryMinLiveUntil := 0, persistentMinLiveUntil := 0 },
    time := { sequence := 100, maxLiveUntil := 6311999 },
    source := 0#256,
    ttlContext := { currentContract := (), footprint := fun _ => some .readWrite,
                    temporaryMinLiveUntil := 0, persistentMinLiveUntil := 0 } }

theorem test_soroban_witness_fits_and_bounds (x : Int) (hx0 : 0 ≤ x) (hx1 : x ≤ 1000000) :
    SacContractBalance.Fits 250000 ∧
    SacContractBalance.Fits (x - 500) ∧
    (100 : UInt32).toNat + 501120 < (1000000 : UInt32).toNat ∧
    SorobanLeanAeneas.I256.InRange (2^127 : Int) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> soroban_witness

theorem test_soroban_witness_membership_and_distinct_ids :
    wTestVault ∈ [wTestUser, wTestVault, wTestTok] ∧
    [wTestUser, wTestVault, wTestTok].Nodup ∧
    wTestVault ≠ wTestUser := by
  refine ⟨?_, ?_, ?_⟩ <;> soroban_witness [wTestTok, wTestVault, wTestUser]

theorem test_soroban_witness_permissiveCtx :
    ConcreteWitness.PermissiveCtx wTestCtx wTestTok 1000000 ∧
    ConcreteWitness.PermissiveCtx (CrossContract.withContractCtx wTestCtx wTestVault) wTestVault 1000000 := by
  have hBase : ConcreteWitness.PermissiveCtx wTestCtx wTestTok 1000000 := by
    soroban_witness [wTestCtx, wTestTok]
  exact ⟨hBase, by soroban_witness⟩

end VerificationTests

end SorobanLeanAeneas.Tactics

#assert_module_standard_axioms
