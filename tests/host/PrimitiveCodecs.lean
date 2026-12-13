import SorobanLean.SDK.PrimitiveCodecs
import SorobanLean.SDK.ConversionTheorems

namespace PrimitiveCodecTests
open SorobanLean.Host SorobanLean.SDK.StorageCodecs ValCodec

-- MuxedAddress accepts an ordinary account and distinguishes ID 0.
theorem plain (k : BitVec 256) : muxedAddress.decode (.address k) = .ok (.inl (.account k)) := rfl
theorem zeroId (k : BitVec 256) : muxedAddress.decode (.muxedAccount k 0) = .ok (.inr (.account k 0)) := rfl
theorem addressRejectsMuxed (k : BitVec 256) : address.decode (.muxedAccount k 0) = .error .unexpectedType := rfl
theorem muxedContract (k : BitVec 256) (n : BitVec 64) :
    muxedAddress.decode (.muxedContract k n) = .ok (.inr (.contract k n)) := rfl

theorem symbolMalformed : sdkSymbol.decode (.symbol "with-dash".toUTF8) = .error .invalidValue := by
  have bad : ¬ ValidSymbol "with-dash".toUTF8 := by decide
  simp only [sdkSymbol, restrictTo, symbol, mkOfRoundtrip, bad, Bind.bind, Except.bind, ↓reduceDIte]
  rfl
theorem symbolLength (b : ByteArray) (long : 32 < b.size) : ¬ ValidSymbol b :=
  fun h => (Nat.not_le_of_lt long) h.1
theorem validSymbol : ValidSymbol "A0_a".toUTF8 := by decide

theorem contractCode (c : UInt32) : contractError.decode (.error ⟨0,c⟩) = .ok c := rfl
theorem hostKind : contractError.decode (.error ⟨9,6⟩) = .error .unexpectedType := rfl
theorem malformedKind : sdkError.decode (.error ⟨10,0⟩) = .error .invalidValue := rfl
theorem malformedCode : sdkError.decode (.error ⟨1,10⟩) = .error .invalidValue := rfl
theorem maxCode : sdkError.decode (.error ⟨0,4294967295⟩) = .ok ⟨⟨0,4294967295⟩, by decide⟩ := rfl

def result := sdkResult u32 contractError (by intro a e h; cases h) contractError_isError
derive_soroban_codec result
theorem resultExact : result.Exact := sdkResult_exact _ _ _ _ u32_exact contractError_exact
theorem success : result.decode (.u32 42) = .ok (.ok 42) := rfl
theorem failure : result.decode (.error ⟨0,42⟩) = .ok (.error 42) := rfl
theorem invalidFailure : result.decode (.error ⟨1,7⟩) = .error .unexpectedType := rfl
theorem wrongSuccess : result.decode (.u64 42) = .error .unexpectedType := rfl
theorem ambiguousResult : ¬ (∀ a e, val.encode a ≠ .error e) :=
  fun h => h (.error ⟨0,1⟩) ⟨0,1⟩ rfl

theorem wrongArraySize : (fixedArray 1).decode (.bytes ByteArray.empty) = .error (.hostError 8 9) :=
  (fixedArray_mismatch _ _ (by decide)).mpr (by decide)
theorem wrongBytesNSize : (bytesN 1).decode (.bytes ByteArray.empty) = .error .unexpectedType :=
  (bytesN_reject_iff _ _).mpr (.inl (by decide))
theorem wrongArrayTag (n) : (fixedArray n).decode .void = .error .unexpectedType := rfl

theorem depthExceeded (wire : ByteArray) : u32.fromXdr 0 wire = .error (.inl .exceededLimit) := rfl
theorem wrongXdrTag (x : BitVec 32) :
    i32.fromXdr 1 (ScValEncode.encode (.u32 x)) = .error (.inr .unexpectedType) := by
  unfold fromXdr
  rw [ScValDecode.u32_roundtrip 0 x]
  rfl
theorem durationGuest (f : GuestAbi.Frame) (w : Value.Word) (n : UInt64) :
    duration.fromGuest f w = .ok n ↔ GuestAbi.admit f w = .ok (.duration n.toBitVec) :=
  fromGuest_exact _ duration_exact _ _ _

end PrimitiveCodecTests
#assert_module_standard_axioms
