import Fields

namespace Adm
open Aeneas Aeneas.Std srbl_abi SorobanLean.Host
open soroban_env_common.val

/-- Format validity precedes frame-local handle resolution. -/
def valid (w : Value.Word) : Bool :=
  if (Value.rawTag w).isObject then decide (Value.minor w = 0)
  else (GuestAbi.immediate w).toOption.isSome

def expected (w : Value.Word) (n : Nat) : Bool :=
  if n < 3 then decide (Value.body w = 0)
  else if n = 3 then GuestAbi.validError (Value.minor w).toNat.toUInt32 (UInt32.ofBitVec (Value.major w))
  else if n < 6 then decide (Value.minor w = 0)
  else if n < 14 then true
  else if n = 14 then decide ((Value.body w).toNat < 2 ^ 54)
  else if 63 < n ∧ n < 80 then decide (Value.minor w = 0)
  else false

theorem format (w : Value.Word) : valid w = expected w (Value.rawTag w).toNat := by
  unfold valid Value.Tag.isObject
  simp only [decide_eq_true_eq]
  split
  next obj =>
    simp only [expected, ite_eq_right (by omega : ¬ (Value.rawTag w).toNat < 3),
      ite_eq_right (by omega : ¬ (Value.rawTag w).toNat = 3),
      ite_eq_right (by omega : ¬ (Value.rawTag w).toNat < 6),
      ite_eq_right (by omega : ¬ (Value.rawTag w).toNat < 14),
      ite_eq_right (by omega : ¬ (Value.rawTag w).toNat = 14), ite_eq_left obj]
  next non =>
    unfold GuestAbi.immediate
    split
    all_goals try rename_i tag
    all_goals try rw [tag]
    all_goals try rfl
    all_goals try (simp [expected] <;> split <;> simp_all <;> rfl)
    case h_15 =>
      have ht : Value.rawTag w = SymbolCodec.smallTag := BitVec.toNat_inj.mp tag
      simp only [SymbolCodec.decodeSmall, ht, true_and]
      change _ = decide ((Value.body w).toNat < 2 ^ 54)
      split
      · rw [decide_eq_true ‹_›]; rfl
      · rw [decide_eq_false ‹_›]; rfl
    case h_16 =>
      have neg (p : Prop) : (p → False) = ¬p := rfl
      simp only [neg] at *
      simp only [expected, ite_eq_right (by omega : ¬ (Value.rawTag w).toNat < 3),
        ite_eq_right (by omega : ¬ (Value.rawTag w).toNat = 3),
        ite_eq_right (by omega : ¬ (Value.rawTag w).toNat < 6),
        ite_eq_right (by omega : ¬ (Value.rawTag w).toNat < 14), ite_eq_right tag, ite_eq_right non]
      rfl

end Adm
#assert_module_standard_axioms
