import ObjectProof
import Production
import Handles

namespace HostLookup
open Aeneas Aeneas.Std srbl_host30.soroban_env_host.host_object
open SorobanLean.Host SorobanLean.Host.Value

theorem relative (h : U32) :
    is_relative_object_handle h = .ok (decide (h.bv.toNat % 2 = 0)) := by
  simp only [is_relative_object_handle, lift, bind_ok, Result.ok.injEq,
    UScalar.eq_equiv_bv_eq, UScalar.bv_and, decide_eq_decide]
  rw [← BitVec.toNat_inj, BitVec.toNat_and]
  change h.bv.toNat &&& 1 = 0 ↔ _
  rw [Nat.and_one_is_mod]

theorem index (h : U32) :
    ∃ i : Usize, handle_to_index h = .ok i ∧ i.val = h.bv.toNat / 2 := by
  simp only [handle_to_index, lift, bind_ok, HShiftRight.hShiftRight,
    UScalar.shiftRight_IScalar, UScalar.shiftRight, UScalarTy.Usize_numBits_eq]
  have hw : 1 < System.Platform.numBits := by
    rcases System.Platform.numBits_eq with he | he <;> rw [he] <;> decide
  rw [ite_eq_left (by decide), show (1#i32).toNat = 1 by rfl, ite_eq_left hw]
  refine ⟨_, rfl, ?_⟩
  change ((UScalar.cast .Usize h).bv >>> 1).toNat = _
  rw [BitVec.toNat_ushiftRight, UScalar.cast_bv_eq, Nat.shiftRight_eq_div_pow]
  rw [BitVec.toNat_setWidth_of_le]
  · rw [UScalarTy.Usize_numBits_eq, UScalarTy.U32_numBits_eq]
    rcases System.Platform.numBits_eq with he | he <;> rw [he] ; decide

/-- Compose extracted functions. No frame lookup or charging in this step. -/
def location (x : U64) : Result (Option (Bool × Nat)) := do
  let opt ← srbl_object_codec.handle x
  match opt with
  | none => Result.ok none
  | some h =>
    let rel ← is_relative_object_handle h
    let i ← handle_to_index h
    Result.ok (some (rel, i.val))

theorem location_correct (x : U64) : location x =
    .ok (if (rawTag x.bv).isObject then
      some (decide ((major x.bv).toNat % 2 = 0), (major x.bv).toNat / 2)
      else none) := by
  obtain ⟨i,hi,hv⟩ := index ⟨major x.bv⟩
  rw [location, ObjectCodec.correct, bind_ok]
  cases (rawTag x.bv).isObject <;> simp only [Bool.false_eq_true, ite_false, ite_true, relative, hi, bind_ok, hv]

theorem lookup (f : GuestAbi.Frame) (x : U64) (v : RuntimeVal)
    (obj : (rawTag x.bv).isObject = true) :
    GuestAbi.admit f x.bv = .ok v ↔ srbl_abi.good x = .ok true ∧
      ∃ (r : Nat) (a : Word) (i : Nat),
        location x = .ok (some (true, r)) ∧ f.relative[r]? = some a ∧
        rawTag a = rawTag x.bv ∧ minor a = 0 ∧
        location ⟨a⟩ = .ok (some (false, i)) ∧
        f.objects[i]? = some v ∧ GuestAbi.objectTag v = rawTag a := by
  rw [Adm.extracted_object_lookup f x v obj]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨even, a, rel, tag, zero, odd, abs, ty⟩
    refine ⟨_, a, _, ?_, rel, tag, zero, ?_, abs, ty⟩
    · simp [location_correct, obj, even]
    · simp [location_correct, tag, obj, odd]
  · rintro ⟨r, a, i, hr, rel, tag, zero, hi, abs, ty⟩
    simp [location_correct, obj] at hr
    simp [location_correct, tag, obj] at hi
    exact ⟨hr.1, a, hr.2.symm ▸ rel, tag, zero, by omega, hi.2.symm ▸ abs, ty⟩

end HostLookup
#assert_module_standard_axioms
#emit_soroban_theorem_type HostLookup.relative
#emit_soroban_theorem_type HostLookup.index
#emit_soroban_theorem_type HostLookup.location_correct
#emit_soroban_theorem_type HostLookup.lookup
