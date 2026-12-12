import SorobanLean.Host.LinearMemory

namespace LinearMemoryTests
open SorobanLean.Host Value LinearMemory

/-- A fixture with just one address and canonical u32s. The absolute
    handle and object table are supplied by these test callbacks. -/
def translate : Translate := fun word =>
  if word = 77 then .ok 0x10000004d
  else if (rawTag word).isObject then .error .invalidValue
  else .ok word

def check : Check := fun word =>
  if word = 0x10000004d then .ok (.contractAddress 42)
  else if fromU32 (major word) = word then .ok (.u32 (major word))
  else .error .unexpectedType

theorem mirror (x : BitVec 32) :
    vecNew (encode [fromU32 x]) 0 1 translate check = .ok (.vector [.u32 x]) := by
  have ne (w : Word) (tag : rawTag w = 77) : fromU32 x ≠ w := by
    intro h
    have eq := congrArg rawTag h
    rw [fromU32, rawTag_packFields, tag] at eq
    contradiction
  have immediate : translate (fromU32 x) = .ok (fromU32 x) := by
    unfold translate
    rw [ite_eq_right (ne 77 rfl)]
    simp [fromU32, Tag.isObject, Tag.u32Val]
  have valid : check (fromU32 x) = .ok (.u32 x) := by
    unfold check
    rw [ite_eq_right (ne 0x10000004d rfl)]
    simp [fromU32]
  simpa using vecNew_u32 [] [] x translate check (by decide) immediate valid

theorem nonzero_offset :
    vecNew [99,4,0,0,0,4,3,2,1,77,0,0,0,0,0,0,0,88] 1 2 translate check =
      .ok (.vector [.u32 0x01020304, .contractAddress 42]) := by rfl

theorem empty :
    vecNew [1] 1 0 translate check = .ok (.vector []) ∧
    vecNew [1] 2 0 translate check = .error (.hostError 1 1) := ⟨rfl, rfl⟩

theorem bounds :
    vecNew [] 0 0x20000000 translate check = .error (.hostError 8 0) ∧
    vecNew [] 0xfffffff8 1 translate check = .error (.hostError 8 0) ∧
    vecNew [] 0xfffffff7 1 translate check = .error (.hostError 1 1) ∧
    vecNew [4,0,0,0,0,0,0] 0 1 translate check = .error (.hostError 1 1) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The second word fails translation before integrity runs on the first. -/
theorem pass_order :
    vecNew (encode [0x104,0x20000004d]) 0 2 translate check = .error .invalidValue ∧
    vecNew (encode [0x104,77]) 0 2 translate check = .error .unexpectedType :=
  ⟨rfl, rfl⟩

end LinearMemoryTests
#assert_module_standard_axioms
