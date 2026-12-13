import Evaluate

namespace SorobanUniversal.Sequence.MeterError
open Aeneas Aeneas.Std srbl_host30 ProductionFlow Metered LiveSchedule CallerFuel
open soroban_env_host.budget soroban_wasmi.store stellar_xdr.generated.contract_cost_type
open Represented Joined Delivery

inductive Cause where
  | conflict
  | limit
  | internal
  | disabled
  deriving DecidableEq

def key : Cause → Xdr
  | .conflict => (2,7)
  | .limit => (7,5)
  | .internal => (7,7)
  | .disabled => (1,6)

def Known (e : Xdr) := ∃ k, e = key k

theorem charge (b : BudgetImpl) (ty : ContractCostType) (n : U64) (e : Xdr)
    (h : (ProductionMeter.charge b ty n).1 = .Err e) : Known e := by
  simp only [ProductionMeter.charge, ProductionMeter.check] at h
  split at h
  · exact ⟨.internal, (core.result.Result.Err.inj h).symm⟩
  split at h
  · exact ⟨.limit, (core.result.Result.Err.inj h).symm⟩
  split at h
  · exact ⟨.limit, (core.result.Result.Err.inj h).symm⟩
  contradiction

theorem debit (b : Budget) (ty : ContractCostType) (n : U64) (e : Xdr)
    (h : ProductionFlow.debit b ty n = .Err e) : Known e := by
  unfold ProductionFlow.debit at h
  split at h
  · exact charge _ _ _ _ h
  exact ⟨.conflict, (core.result.Result.Err.inj h).symm⟩

theorem domain (b : Budget) (f : Fuel) (enabled : Bool) (p : Phase) (e : Xdr)
    (h : (outcome ⟨b, f, if enabled then none else some (1,6)⟩ p).1 = .Err e) :
    Known e ∨ (p = .replenish ∧ f ≠ ProductionMeter.zero ∧ e = dirty) := by
  cases p with
  | dispatch => exact .inl (debit _ _ _ _ h)
  | settlement =>
    cases enabled
    · exact .inl ⟨.disabled, (core.result.Result.Err.inj h).symm⟩
    simp only [outcome, refund, ↓reduceIte] at h
    cases he : ProductionFlow.debit b .WasmInsnExec (used f) with
    | Ok => rw [he] at h; contradiction
    | Err v =>
      rw [he] at h
      cases core.result.Result.Err.inj h
      exact .inl (debit _ _ _ _ he)
  | replenish =>
    cases enabled
    · exact .inl ⟨.disabled, (core.result.Result.Err.inj h).symm⟩
    simp only [outcome, refill, ↓reduceIte] at h
    split at h
    · split at h
      · contradiction
      exact .inl ⟨.conflict, (core.result.Result.Err.inj h).symm⟩
    rename_i dirtyFuel
    exact .inr ⟨rfl, fun eq => dirtyFuel ((clean_zero f).mpr eq), (core.result.Result.Err.inj h).symm⟩

end SorobanUniversal.Sequence.MeterError
#assert_module_standard_axioms
#emit_soroban_theorem_type SorobanUniversal.Sequence.MeterError.charge
#emit_soroban_theorem_type SorobanUniversal.Sequence.MeterError.debit
#emit_soroban_theorem_type SorobanUniversal.Sequence.MeterError.domain
