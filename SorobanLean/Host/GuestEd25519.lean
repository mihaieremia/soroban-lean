import SorobanLean.Host.Ed25519
import SorobanLean.Host.GuestInt256

namespace SorobanLean.Host.GuestEd25519

open SorobanLean.Wasm
open GuestObjects (Table Word)

def invalidInput : Trap := .hostError 5 2
def unexpectedSignatureSize : Trap := .hostError 4 9

def supports (imported : Import) : Bool :=
  imported.moduleName == "c" && imported.fieldName == "0"

def linkImport (wasm : Module) (imported : Import) : Except Trap Unit := do
  unless supports imported do throw .unsupportedImport
  let some signature := wasm.types[imported.typeIndex]? | throw .badIndex
  unless signature.params == #[.i64, .i64, .i64] && signature.result == some .i64 do
    throw .typeMismatch

private def readKey (bytes : ByteArray) : Except Trap Ed25519.Key :=
  match Ed25519.decodeKey bytes with
  | none => .error invalidInput
  | some key => .ok key

private def checkSignatureSize (bytes : ByteArray) : Except Trap Unit :=
  if bytes.size = 64 then .ok () else .error unexpectedSignatureSize

private def verifyChecked (key : Ed25519.Key) (message signature : ByteArray) : Except Trap Unit :=
  if Ed25519.verifyStrict key message signature then .ok () else .error invalidInput

/-- Decoded semantics of Soroban's Ed25519 verification host function. -/
def verify (publicKey message signature : ByteArray) : Except Trap Unit := do
  let key ← readKey publicKey
  checkSignatureSize signature
  verifyChecked key message signature

private def execute (table : Table) : List Wasm.Value → Except Trap Unit
  | [.i64 key, .i64 message, .i64 signature] => do
    let publicKey ← GuestObjects.readBytesArgument table key
    let payload ← GuestObjects.readBytesArgument table message
    let signature ← GuestObjects.readBytesArgument table signature
    verify publicKey payload signature
  | _ => .error .typeMismatch

def invoke : VM.Host Table := fun imported args memory table =>
  let result := if supports imported then execute table args.toList else .error .unsupportedImport
  { result := result.map (fun _ => some (.i64 Value.fromVoid)), memory, state := table }

/-!
Pinned import `c/0`. The VM result is `verify`, and `verify_success` is the
Lean Ed25519 specification. Nothing here equates that function to a pinned
Rust crate. Resource charges are outside.
-/

theorem verify_wire (table : Table) (memory : Option MemoryState)
    (keyWord messageWord signatureWord : Word) (key message signature : ByteArray)
    (readKeyBytes : GuestObjects.readBytesArgument table keyWord = .ok key)
    (readMessage : GuestObjects.readBytesArgument table messageWord = .ok message)
    (readSignature : GuestObjects.readBytesArgument table signatureWord = .ok signature) :
    invoke ⟨"c", "0", 0⟩ #[.i64 keyWord, .i64 messageWord, .i64 signatureWord] memory table =
      { result := (verify key message signature).map (fun _ => some (.i64 Value.fromVoid))
        memory, state := table } := by
  simp [invoke, execute, supports, readKeyBytes, readMessage, readSignature, Bind.bind, Except.bind]

theorem invalid_key_precedes_signature_size (key message signature : ByteArray)
    (invalid : Ed25519.decodeKey key = none) :
    verify key message signature = .error invalidInput := by
  simp [verify, readKey, invalid, Bind.bind, Except.bind]

theorem invalid_signature_size (key message signature : ByteArray) (decoded : Ed25519.Key)
    (valid : Ed25519.decodeKey key = some decoded) (size : signature.size ≠ 64) :
    verify key message signature = .error unexpectedSignatureSize := by
  simp [verify, readKey, checkSignatureSize, valid, size, Bind.bind, Except.bind]

theorem verify_success (key message signature : ByteArray) :
    verify key message signature = .ok () ↔
      ∃ decoded, Ed25519.decodeKey key = some decoded ∧
        Ed25519.verifyStrict decoded message signature = true := by
  cases decoded : Ed25519.decodeKey key with
  | none => simp [verify, readKey, decoded, Bind.bind, Except.bind]
  | some value =>
    by_cases strict : Ed25519.verifyStrict value message signature = true
    · have size := ((Ed25519.verifyStrict_spec _ _ _).mp strict).1
      simp [verify, readKey, decoded, checkSignatureSize, size, verifyChecked, strict, Bind.bind,
        Except.bind]
    · by_cases size : signature.size = 64 <;>
      simp [verify, readKey, decoded, checkSignatureSize, size, verifyChecked, strict, Bind.bind,
        Except.bind]

theorem verify_vm (table : Table) (memory : Option MemoryState)
    (keyWord messageWord signatureWord : Word) (key message signature : ByteArray)
    (readKeyBytes : GuestObjects.readBytesArgument table keyWord = .ok key)
    (readMessage : GuestObjects.readBytesArgument table messageWord = .ok message)
    (readSignature : GuestObjects.readBytesArgument table signatureWord = .ok signature) :
    invoke ⟨"c", "0", 0⟩ #[.i64 keyWord, .i64 messageWord, .i64 signatureWord] memory table =
      { result := (verify key message signature).map (fun _ => some (.i64 Value.fromVoid))
        memory, state := table } ∧
      (verify key message signature = .ok () ↔
        ∃ decoded, Ed25519.decodeKey key = some decoded ∧
          Ed25519.verifyStrict decoded message signature = true) :=
  ⟨verify_wire table memory keyWord messageWord signatureWord key message signature
      readKeyBytes readMessage readSignature,
    verify_success key message signature⟩

end SorobanLean.Host.GuestEd25519
