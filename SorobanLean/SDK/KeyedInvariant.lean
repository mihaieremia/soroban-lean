import SorobanLean.SDK.KeyedHistory

/-! A predicate on the complete typed read includes absence and decoding
errors. Only successful edits of the queried key need a preservation proof.
No claim is made here about fees, events or other state components. -/
namespace SorobanLean.SDK.TypedStorage.KeyedHistory
open SorobanLean.Host SorobanLean.Host.LedgerState SorobanLean.SDK.Invocation

variable {K V A : Type} (c : Cell K V)
    (action : A → Action Unit) (edit : A → Edit K V)
    (P : Except HostError (Option V) → Prop)

theorem preserve_read
    (bound : ∀ a, action a = applyEdit c (edit a))
    (xs : List A) (s : State) (initial : P (c.read s))
    (checked : ∀ a ∈ xs, ∀ pre post, runTx (action a) pre = (.ok (), post) →
      c.key = (edit a).key → P (.ok (edit a).value)) :
    P (c.read (execute action xs s).2) := by
  induction xs generalizing s with
  | nil => exact initial
  | cons a xs ih =>
    generalize h : runTx (action a) s = p
    obtain ⟨r, t⟩ := p
    simp only [execute, h]
    apply ih t _ (fun b hb => checked b (List.mem_cons_of_mem _ hb))
    have stepEq := h
    rw [bound] at stepEq
    rw [step c _ stepEq]
    cases r with
    | error => exact initial
    | ok u =>
      cases u
      unfold predict
      simp only
      split
      · rename_i same
        exact checked a (by simp) s t h (c.kc.injective same)
      · exact initial

theorem disjoint_history
    (bound : ∀ a, action a = applyEdit c (edit a))
    (xs : List A) (s : State)
    (apart : ∀ a ∈ xs, c.key ≠ (edit a).key) :
    c.read (execute action xs s).2 = c.read s :=
  preserve_read c action edit (fun result => result = c.read s) bound xs s rfl
    (fun a ha _ _ _ same => False.elim (apart a ha same))

end SorobanLean.SDK.TypedStorage.KeyedHistory
#assert_module_standard_axioms
