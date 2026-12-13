import Format
import Symbol
import Error

namespace Adm
open Aeneas Aeneas.Std srbl_abi SorobanLean.Host
open soroban_env_common.val
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

theorem correct (x : U64) : good x = .ok (valid x.bv) := by
  rw [format, good, Val.from_payload, bind_ok, Val.is_good, Val.get_tag, get_tag,
    bind_ok, Tag.from_u8]
  rw [show (⟨Value.rawTag x.bv⟩ : U8).val = (Value.rawTag x.bv).toNat by rfl]
  generalize (Value.rawTag x.bv).toNat = n
  split
  all_goals simp only [bind_ok]
  case h_32 =>
    have neg (p : Prop) : (p → False) = ¬p := rfl
    simp only [neg] at *
    unfold expected
    repeat rw [ite_eq_right (by omega)]
  all_goals first | exact body_zero x | exact minor_zero x | exact AdmissionSymbol.correct x
                  | exact AdmissionError.correct x | rfl

theorem admission (f : GuestAbi.Frame) (x : U64) :
    ∃ b : Bool, good x = .ok b ∧
    (GuestAbi.admit f x.bv).toOption.isSome =
      (b &&
        (GuestAbi.translate f x.bv >>= GuestAbi.check f).toOption.isSome) := by
  refine ⟨_, correct x, ?_⟩
  unfold GuestAbi.admit valid
  cases h : (Value.rawTag x.bv).isObject
  · simp [GuestAbi.translate, h]
    change (GuestAbi.check f x.bv).toOption.isSome = true → _
    simp [GuestAbi.check, h]
  · by_cases hm : Value.minor x.bv = 0#24 <;> simp [hm, Except.toOption]

end Adm
#assert_module_standard_axioms
#emit_soroban_theorem_type Adm.correct
#emit_soroban_theorem_type Adm.admission
