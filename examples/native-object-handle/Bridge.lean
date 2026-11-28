import NativeHandle.Code.Funs
import SorobanLean.Host.GuestObjects

namespace NativeHandle.Bridge

open Aeneas.Std
open NativeHandle.Code.host_object
open SorobanLean.Host

theorem relative_matches (handle : U32) :
    is_relative_object_handle handle = .ok (decide (handle.val % 2 = 0)) := by
  simp only [is_relative_object_handle, lift, bind_ok]
  apply congrArg Result.ok
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  have parity : (handle &&& 1#u32).val = handle.val % 2 := by
    change (handle.bv &&& (1 : BitVec 32)).toNat = _
    rw [BitVec.toNat_and]
    exact Nat.and_one_is_mod handle.val
  constructor
  · intro zero
    have projected := congrArg UScalar.val zero
    have zeroValue : (0#u32).val = 0 := rfl
    simpa only [parity, zeroValue] using projected
  · intro even
    apply UScalar.eq_of_val_eq
    rw [parity, even]
    rfl

def decodedIndex (handle : U32) : Result Nat := do
  let index ← handle_to_index handle
  pure index.val

theorem index_matches (handle : U32) : decodedIndex handle = .ok (handle.val / 2) := by
  have shift (value : Usize) : value >>> 1#i32 = .ok ⟨value.bv >>> (1 : Nat)⟩ := by
    have count : 1 < UScalarTy.Usize.numBits := by
      change 1 < System.Platform.numBits
      rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
    change UScalar.shiftRight value 1 = _
    simp only [UScalar.shiftRight, count, ite_true, BitVec.ushiftRight_eq]
  simp only [decodedIndex, handle_to_index, lift, bind_ok, shift]
  change Result.ok ((UScalar.cast .Usize handle).bv >>> (1 : Nat)).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  change Result.ok ((UScalar.cast .Usize handle).val / 2) = _
  rw [U32.cast_Usize_val_eq]

theorem guest_reference_matches (index : Nat) (tag : Value.Tag) (fits : index < 2^31) :
    let handle : U32 := ⟨Value.major (GuestObjects.reference index tag)⟩
    is_relative_object_handle handle = .ok true ∧ decodedIndex handle = .ok index := by
  let handle : U32 := ⟨Value.major (GuestObjects.reference index tag)⟩
  change is_relative_object_handle handle = .ok true ∧ decodedIndex handle = .ok index
  have handleValue : handle.val = 2 * index := by
    change (Value.major (GuestObjects.reference index tag)).toNat = 2 * index
    simp only [GuestObjects.reference, Value.major_packFields, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [relative_matches, index_matches, handleValue]
  simp

end NativeHandle.Bridge
