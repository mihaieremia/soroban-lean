import SorobanLean.Host.ScalarCodec
import SorobanLean.ProofAudit

namespace SorobanLean.Host.ScalarObjects

/-! Protocol 30 decoded numeric object payloads. The signed and unsigned
    imports use distinct types, including the signed high i128 limb.
    Host allocation, object-table lookup and metering are assumed successful.
    The existing ScalarCodec definitions supply 128-bit and time operations. -/

structure U64Object where
  value : UInt64

structure I64Object where
  value : Int64

def obj_from_u64 (n : UInt64) : U64Object := ⟨n⟩
def obj_to_u64 (obj : U64Object) : UInt64 := obj.value
def obj_from_i64 (n : Int64) : I64Object := ⟨n⟩
def obj_to_i64 (obj : I64Object) : Int64 := obj.value

theorem unsigned_roundtrip (n : UInt64) : obj_to_u64 (obj_from_u64 n) = n := rfl
theorem signed_roundtrip (n : Int64) : obj_to_i64 (obj_from_i64 n) = n := rfl

theorem signed_limbs (hi : Int64) (lo : UInt64) :
    let bits := ScalarCodec.obj_from_i128_pieces hi.toBitVec lo.toBitVec
    Int64.ofBitVec (ScalarCodec.obj_to_i128_hi64 bits) = hi ∧
    UInt64.ofBitVec (ScalarCodec.obj_to_i128_lo64 bits) = lo ∧
    bits.toInt = 2^64 * hi.toInt + lo.toNat := by
  simp only [ScalarCodec.obj_to_i128_hi64_from_pieces, ScalarCodec.obj_to_i128_lo64_from_pieces]
  exact ⟨rfl, trivial, ScalarCodec.obj_from_i128_pieces_spec _ _⟩

end SorobanLean.Host.ScalarObjects
#assert_module_standard_axioms
