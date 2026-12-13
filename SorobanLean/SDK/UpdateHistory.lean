import SorobanLean.SDK.EffectfulStorage

/-! Sequences of SDK updates, each executed in its own transaction. The
    context, key and closure may change on every request. -/
namespace SorobanLean.SDK.UpdateHistory

open SorobanLean.Host SorobanLean.Host.LedgerState
open SorobanLean.SDK.StorageCodecs SorobanLean.SDK.Invocation SorobanLean.SDK.EffectfulStorage

structure Request (κ ν ε : Type) where
  ctx : Context
  d : Host.Storage.Durability
  kc : KeyCodec κ
  vc : ValCodec ν
  key : κ
  callback : Option ν → Action (Except ε ν)

variable {κ ν ε : Type}
abbrev Output (ν ε : Type) := Except HostError (Except ε ν)

def execute (r : Request κ ν ε) (s : State) :=
  runTx (tryUpdate r.ctx r.d r.kc r.vc r.key r.callback) s

def read (r : Request κ ν ε) (s : State) :=
  ledgerGet r.ctx s r.d r.kc r.vc r.key

/-- An application error keeps callback effects. A host error restores
    storage, even if it happens after a callback performed writes. -/
def Observed (r : Request κ ν ε) (s : State) (out : Output ν ε) (t : State) : Prop :=
  match out with
  | .error e => t.store = s.store ∧ read r t = read r s ∧
      ∃ failed, (tryUpdate r.ctx r.d r.kc r.vc r.key r.callback).run s = (.error e, failed) ∧
        t = rollbackChild s failed
  | .ok (.error reason) => ∃ old, read r s = .ok old ∧
      (r.callback old).run s = (.ok (.error reason), t)
  | .ok (.ok v) => read r t = .ok (some v) ∧ ∃ old after, read r s = .ok old ∧
      (r.callback old).run s = (.ok (.ok v), after) ∧
      putContractData r.ctx after r.d (r.kc.encode r.key) (r.vc.encode v) = .ok t

theorem observed (r : Request κ ν ε) (s : State) :
    Observed r s (execute r s).1 (execute r s).2 := by
  unfold execute runTx
  cases h : (tryUpdate r.ctx r.d r.kc r.vc r.key r.callback).run s with
  | mk result t =>
    cases result with
    | error err => exact ⟨rfl, rfl, t, h, rfl⟩
    | ok value =>
      cases value with
      | ok v => exact ⟨try_update_readback h, success_iff.mp h⟩
      | error reason =>
        unfold ExceptT.run tryUpdate at h
        split at h
        · cases h
        next old prior =>
          split at h
          · cases h
          next e after cb =>
            cases h
            exact ⟨old, prior, cb⟩
          · split at h <;> cases h

def run : List (Request κ ν ε) → State → List (Output ν ε) × State
  | [], s => ([], s)
  | r :: rs, s =>
    let step := execute r s
    let tail := run rs step.2
    (step.1 :: tail.1, tail.2)

/-- Any predicate preserved by the three observed outcomes holds after
    the complete transaction history, including its ordered results. -/
theorem induction (P : List (Output ν ε) → State → Prop)
    (step : ∀ (r : Request κ ν ε) s out t prior, P prior s → Observed r s out t →
      P (prior ++ [out]) t)
    (rs : List (Request κ ν ε)) (s : State) (prior : List (Output ν ε)) (initial : P prior s) :
    P (prior ++ (run rs s).1) (run rs s).2 := by
  induction rs generalizing s prior with
  | nil => simpa [run]
  | cons r rs ih =>
    have next := step r s _ _ prior initial (observed r s)
    simpa only [run, List.append_assoc, List.singleton_append] using ih _ _ next

theorem result_count (rs : List (Request κ ν ε)) (s : State) :
    (run rs s).1.length = rs.length := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih => simp only [run, List.length_cons, ih]

theorem failed_history (rs : List (Request κ ν ε)) (s : State)
    (failed : ∀ out ∈ (run rs s).1, ∃ e, out = .error e) :
    (run rs s).2.store = s.store := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨e, he⟩ := failed (execute r s).1 (by simp [run])
    have obs := observed r s
    rw [he] at obs
    have tail := ih (execute r s).2 (fun out h => failed out (by simp [run, h]))
    exact tail.trans obs.1

end SorobanLean.SDK.UpdateHistory
#assert_module_standard_axioms
