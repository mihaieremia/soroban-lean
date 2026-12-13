import ShadowBridge

namespace ShadowBudget
open BudgetWriteback Aeneas Aeneas.Std srbl_host30 ProductionMeter
open soroban_env_host.budget stellar_xdr.generated.contract_cost_type

/-- All aliases see the same protected fields. Other allocations are untouched. -/
def Protected (p : Nat) (h k : Heap) : Prop :=
  (k p).flag = (h p).flag ∧
  (k p).value.is_in_shadow_mode = (h p).value.is_in_shadow_mode ∧
  resources (k p).value = resources (h p).value ∧
  ∀ i, i ≠ p → k i = h i

theorem protected_refl (p : Nat) (h : Heap) : Protected p h h :=
  ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

theorem protected_trans (p : Nat) (h k l : Heap)
    (hk : Protected p h k) (kl : Protected p k l) : Protected p h l :=
  ⟨kl.1.trans hk.1, kl.2.1.trans hk.2.1, kl.2.2.1.trans hk.2.2.1,
   fun i e => (kl.2.2.2 i e).trans (hk.2.2.2 i e)⟩

theorem protected_step (p : Nat) (h : Heap) (ty : ContractCostType) (n : U64)
    (active : (h p).value.is_in_shadow_mode = true) :
    Protected p h (step h p ty n).2 := by
  by_cases free : (h p).flag = 0
  · have sh := (ProductionMeter.frame (h p).value ty n).2.2.2.1
    simp only [Protected, step, free, ite_true, setValue, sh, charge_resources _ ty n active, true_and]
    intro i ne
    simp [ne]
  · simp only [step, ite_eq_right free]
    exact protected_refl p h

theorem protected_shadow (p : Nat) (h : Heap) (f : Heap → Heap)
    (safe : ∀ s, (s p).value.is_in_shadow_mode = true → Protected p s (f s)) :
    Protected p h (shadow p f h) := by
  by_cases free : (h p).flag = 0
  · cases ok : allowed (h p).value with
    | false => rw [skipped h p f ok]; exact protected_refl p h
    | true =>
      rw [started h p f free ok]
      have safe' := safe (mode h p true) (by simp [mode, setValue])
      have restored : (f (mode h p true) p).flag = 0 :=
        safe'.1.trans (by simp [mode, setValue, free])
      simp only [leave, restored, ite_true]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [mode, setValue] using safe'.1
      · simp [mode, setValue]
      · simpa [mode, setValue, resources] using safe'.2.2.1
      · intro i ne
        simpa [mode, setValue, ne] using safe'.2.2.2 i ne
  · rw [(failed_entry h p f free).2]
    exact protected_refl p h

/-- Finite compositions can retain the updated heap on either charge status. -/
inductive Safe (p : Nat) : (Heap → Heap) → Prop
  | skip : Safe p id
  | debit (ty : ContractCostType) (n : U64) : Safe p (fun h => (step h p ty n).2)
  | seq {a b : Heap → Heap} : Safe p a → Safe p b → Safe p (b ∘ a)
  | wrap {a : Heap → Heap} : Safe p a → Safe p (shadow p a)

theorem composition {p : Nat} {f : Heap → Heap} (safe : Safe p f) :
    ∀ h, (h p).value.is_in_shadow_mode = true → Protected p h (f h) := by
  induction safe with
  | skip => exact fun h _ => protected_refl p h
  | debit ty n => exact fun h => protected_step p h ty n
  | seq _ _ a b =>
    intro h on_
    have first := a h on_
    exact protected_trans _ _ _ _ first (b _ (first.2.1.trans on_))
  | wrap _ ih => exact fun h _ => protected_shadow _ _ _ ih

theorem resource_preservation {p : Nat} {f : Heap → Heap} (safe : Safe p f) (h : Heap) :
    Protected p h (shadow p f h) := protected_shadow _ _ _ (composition safe)

end ShadowBudget
#assert_module_standard_axioms
#emit_soroban_theorem_type ShadowBudget.protected_step
#emit_soroban_theorem_type ShadowBudget.protected_shadow
#emit_soroban_theorem_type ShadowBudget.composition
#emit_soroban_theorem_type ShadowBudget.resource_preservation
