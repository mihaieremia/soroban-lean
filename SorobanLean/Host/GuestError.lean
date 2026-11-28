import SorobanLean.Host.RuntimeVal
import SorobanLean.Host.Value
import SorobanLean.Wasm.VM

namespace SorobanLean.Host.GuestError

open SorobanLean.Wasm

def IsValid (error : ScError) : Prop :=
  error.kind.toNat < 10 ∧ (error.kind = 0 ∨ error.code.toNat < 10)

instance (error : ScError) : Decidable (IsValid error) := by
  unfold IsValid
  infer_instance

def invalidInput : Trap := .hostError 8 2

def word (error : ScError) : Value.Word :=
  Value.packFields error.code.toBitVec (error.kind.toBitVec.setWidth 24) 3

def encode (error : ScError) : Except Trap Value.Word :=
  if IsValid error then .ok (word error) else .error invalidInput

def decode (wire : Value.Word) : Except Trap ScError :=
  let error : ScError := ⟨UInt32.ofNat (Value.minor wire).toNat, UInt32.ofBitVec (Value.major wire)⟩
  if Value.rawTag wire = 3 ∧ IsValid error then .ok error
  else .error invalidInput

/-- Explicit failure applies only to a contract error. -/
def fail (error : ScError) : Trap :=
  if error.kind = 0 then .hostError 0 error.code else .hostError 2 8

/-- A successful Wasm return carrying an error word fails the host frame. -/
def checkReturn : RuntimeVal → Except Trap RuntimeVal
  | .error error =>
    if error.kind = 0 then .error (.hostError 0 error.code) else .error (.hostError 2 6)
  | value => .ok value

theorem decode_word (error : ScError) (valid : IsValid error) :
    decode (word error) = .ok error := by
  have kindBound : error.kind.toNat < 2^24 := by
    unfold IsValid at valid
    omega
  have kind : UInt32.ofNat (error.kind.toBitVec.setWidth 24).toNat = error.kind := by
    rw [BitVec.toNat_setWidth]
    change UInt32.ofNat (error.kind.toNat % 2^24) = error.kind
    rw [Nat.mod_eq_of_lt kindBound, UInt32.ofNat_toNat]
  have roundtrip : ScError.mk (UInt32.ofNat (error.kind.toBitVec.setWidth 24).toNat)
      (UInt32.ofBitVec error.code.toBitVec) = error := by
    rw [kind]
  simp only [decode, word, Value.rawTag_packFields, Value.minor_packFields,
    Value.major_packFields, roundtrip, true_and, ite_eq_left valid]

theorem encode_decode (error : ScError) (wire : Value.Word)
    (encoded : encode error = .ok wire) : decode wire = .ok error := by
  by_cases valid : IsValid error
  · obtain rfl : word error = wire := by simpa [encode, valid] using encoded
    exact decode_word error valid
  · simp [encode, valid] at encoded

@[simp] theorem fail_contract (code : UInt32) :
    fail ⟨0, code⟩ = .hostError 0 code := rfl

theorem fail_noncontract (error : ScError) (kind : error.kind ≠ 0) :
    fail error = .hostError 2 8 := by simp [fail, kind]

@[simp] theorem return_contract_error (code : UInt32) :
    checkReturn (.error ⟨0, code⟩) = .error (.hostError 0 code) := rfl

theorem return_noncontract_error (error : ScError) (kind : error.kind ≠ 0) :
    checkReturn (.error error) = .error (.hostError 2 6) := by simp [checkReturn, kind]

def supports (imported : Import) : Bool :=
  imported.moduleName == "x" && imported.fieldName == "5"

def linkImport (wasm : Module) (imported : Import) : Except Trap Unit := do
  unless supports imported do throw .unsupportedImport
  let some signature := wasm.types[imported.typeIndex]? | throw .badIndex
  unless signature.params == #[.i64] && signature.result == some .i64 do throw .typeMismatch

def invoke : VM.Host σ := fun imported args memory state =>
  let trap := if supports imported then
    match args.toList with
    | [.i64 wire] =>
      match decode wire with
      | .ok error => fail error
      | .error invalid => invalid
    | _ => Trap.typeMismatch
  else Trap.unsupportedImport
  { result := .error trap, memory, state }

theorem fail_wire (wire : Value.Word) (error : ScError) (memory : Option MemoryState) (state : σ)
    (decoded : decode wire = .ok error) :
    invoke ⟨"x", "5", 0⟩ #[.i64 wire] memory state =
      { result := .error (fail error), memory, state } := by
  simp [invoke, supports, decoded]

end SorobanLean.Host.GuestError
