import Protocol.Funs
import SorobanLean.ProofAudit

open Aeneas Aeneas.Std Result protocol

namespace Linked

theorem initialization : initial = ok (0#u32, 0#u32) := by rfl

theorem success (l r d c : Std.U32) (fits : l.val + d.val ≤ Std.U32.max)
    (allowed : l.val + d.val ≤ c.val) :
    ∃ n, add l d = ok (some n) ∧ accept n c = ok (some n) ∧
      transaction l r d c = ok (some n, n, n) ∧ n.val = l.val + d.val := by
  have spec := Std.U32.checked_add_bv_spec l d
  cases h : Std.U32.checked_add l d with
  | none => rw [h] at spec; exact False.elim (Nat.not_lt.mpr fits spec)
  | some n =>
    rw [h] at spec
    exact ⟨n, by simp [transaction, add, accept, h, Nat.not_lt.mpr allowed, spec.2.1]⟩

theorem failure (l r d c : Std.U32) (overflow : Std.U32.max < l.val + d.val) :
    add l d = ok none ∧ transaction l r d c = ok (none, l, r) := by
  have spec := Std.U32.checked_add_bv_spec l d
  cases h : Std.U32.checked_add l d with
  | none => simp [transaction, add, h]
  | some n => rw [h] at spec; exact False.elim (Nat.not_lt.mpr spec.1 overflow)

theorem rollback (l r d c : Std.U32) (fits : l.val + d.val ≤ Std.U32.max)
    (over : c.val < l.val + d.val) :
    ∃ n, add l d = ok (some n) ∧ accept n c = ok none ∧
      transaction l r d c = ok (none, l, r) ∧ n.val = l.val + d.val := by
  have spec := Std.U32.checked_add_bv_spec l d
  cases h : Std.U32.checked_add l d with
  | none => rw [h] at spec; exact False.elim (Nat.not_lt.mpr fits spec)
  | some n =>
    rw [h] at spec
    exact ⟨n, by simp [transaction, add, accept, h, over, spec.2.1]⟩

end Linked
#assert_module_standard_axioms
