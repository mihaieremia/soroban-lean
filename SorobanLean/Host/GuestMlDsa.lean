import SorobanLean.Host.MlDsa
import SorobanLean.Host.GuestObjects
import SorobanLean.Wasm.SorobanMeta

namespace SorobanLean.Host.GuestMlDsa

open SorobanLean.Wasm
open GuestObjects (Table Word readBytesArgument)
open MlDsa (Variant)

def operation (imported : Import) : Option Variant :=
  match imported.moduleName, imported.fieldName with
  | "c", "A" => some .mlDsa44
  | "c", "B" => some .mlDsa65
  | "c", "C" => some .mlDsa87
  | _, _ => none

def supports (imported : Import) : Bool := (operation imported).isSome

def linkImport (wasm : Module) (imported : Import) : Except Trap Unit := do
  unless supports imported do throw .unsupportedImport
  let version ← (SorobanMeta.check wasm).mapError fun error =>
    .hostError error.scError.1 error.scError.2
  if version.protocol < 30 then throw (.hostError 1 6)
  let some signature := wasm.types[imported.typeIndex]? | throw .badIndex
  unless signature.params == Array.replicate 4 .i64 && signature.result == some .i64 do
    throw .typeMismatch

def invalidInput : Trap := .hostError 5 2

def verify (variant : Variant) (key message signature context : ByteArray) : Except Trap Unit :=
  if MlDsa.verify variant key message signature context then .ok () else .error invalidInput

private def execute (table : Table) (variant : Variant) : List Wasm.Value → Except Trap Unit
  | [.i64 key, .i64 message, .i64 signature, .i64 context] => do
    -- The VM dispatch checks each bytes object argument before entering the host function.
    let key ← readBytesArgument table key
    let message ← readBytesArgument table message
    let signature ← readBytesArgument table signature
    let context ← readBytesArgument table context
    verify variant key message signature context
  | _ => .error .typeMismatch

def invoke : VM.Host Table := fun imported args memory table =>
  let result : Except Trap Unit := match operation imported with
    | none => .error .unsupportedImport
    | some variant => execute table variant args.toList
  { result := result.map (fun _ => some (.i64 Host.Value.fromVoid)), memory, state := table }

theorem verify_success (variant : Variant) (key message signature context : ByteArray) :
    verify variant key message signature context = .ok () ↔
      key.size = variant.keySize ∧ context.size ≤ 255 ∧
      ∃ decoded, MlDsa.decodeSignature variant signature = some decoded ∧
        MlDsa.verifyDecoded variant key message context decoded = true := by
  rw [← MlDsa.verify_iff]
  cases checked : MlDsa.verify variant key message signature context <;> simp [verify, checked]

theorem verify_wire (table : Table) (memory : Option MemoryState) (imported : Import)
    (variant : Variant) (identified : operation imported = some variant)
    (keyWire messageWire sigWire contextWire : Word) (key message signature context : ByteArray)
    (readKey : readBytesArgument table keyWire = .ok key)
    (readMessage : readBytesArgument table messageWire = .ok message)
    (readSig : readBytesArgument table sigWire = .ok signature)
    (readContext : readBytesArgument table contextWire = .ok context) :
    invoke imported #[.i64 keyWire, .i64 messageWire, .i64 sigWire, .i64 contextWire] memory table =
      { result := (verify variant key message signature context).map
          (fun _ => some (.i64 Host.Value.fromVoid)), memory, state := table } := by
  simp [invoke, identified, execute, readKey, readMessage, readSig, readContext, Bind.bind, Except.bind]

/-!
Pinned imports `c/A`, `c/B`, and `c/C`. `operation` is discharged inside the
proof. The VM result is `verify` for that variant, and `verify_success` is the
Lean ML-DSA specification. Nothing here equates it to a pinned Rust crate.
Resource charges are outside.
-/

theorem verify_ml_dsa_44_vm (table : Table) (memory : Option MemoryState)
    (keyWire messageWire sigWire contextWire : Word) (key message signature context : ByteArray)
    (readKey : readBytesArgument table keyWire = .ok key)
    (readMessage : readBytesArgument table messageWire = .ok message)
    (readSig : readBytesArgument table sigWire = .ok signature)
    (readContext : readBytesArgument table contextWire = .ok context) :
    invoke ⟨"c", "A", 0⟩ #[.i64 keyWire, .i64 messageWire, .i64 sigWire, .i64 contextWire]
        memory table =
      { result := (verify .mlDsa44 key message signature context).map
          (fun _ => some (.i64 Host.Value.fromVoid)), memory, state := table } ∧
      (verify .mlDsa44 key message signature context = .ok () ↔
        key.size = Variant.keySize .mlDsa44 ∧ context.size ≤ 255 ∧
        ∃ decoded, MlDsa.decodeSignature .mlDsa44 signature = some decoded ∧
          MlDsa.verifyDecoded .mlDsa44 key message context decoded = true) :=
  ⟨verify_wire table memory ⟨"c", "A", 0⟩ .mlDsa44 rfl keyWire messageWire sigWire contextWire
      key message signature context readKey readMessage readSig readContext,
    verify_success .mlDsa44 key message signature context⟩

theorem verify_ml_dsa_65_vm (table : Table) (memory : Option MemoryState)
    (keyWire messageWire sigWire contextWire : Word) (key message signature context : ByteArray)
    (readKey : readBytesArgument table keyWire = .ok key)
    (readMessage : readBytesArgument table messageWire = .ok message)
    (readSig : readBytesArgument table sigWire = .ok signature)
    (readContext : readBytesArgument table contextWire = .ok context) :
    invoke ⟨"c", "B", 0⟩ #[.i64 keyWire, .i64 messageWire, .i64 sigWire, .i64 contextWire]
        memory table =
      { result := (verify .mlDsa65 key message signature context).map
          (fun _ => some (.i64 Host.Value.fromVoid)), memory, state := table } ∧
      (verify .mlDsa65 key message signature context = .ok () ↔
        key.size = Variant.keySize .mlDsa65 ∧ context.size ≤ 255 ∧
        ∃ decoded, MlDsa.decodeSignature .mlDsa65 signature = some decoded ∧
          MlDsa.verifyDecoded .mlDsa65 key message context decoded = true) :=
  ⟨verify_wire table memory ⟨"c", "B", 0⟩ .mlDsa65 rfl keyWire messageWire sigWire contextWire
      key message signature context readKey readMessage readSig readContext,
    verify_success .mlDsa65 key message signature context⟩

theorem verify_ml_dsa_87_vm (table : Table) (memory : Option MemoryState)
    (keyWire messageWire sigWire contextWire : Word) (key message signature context : ByteArray)
    (readKey : readBytesArgument table keyWire = .ok key)
    (readMessage : readBytesArgument table messageWire = .ok message)
    (readSig : readBytesArgument table sigWire = .ok signature)
    (readContext : readBytesArgument table contextWire = .ok context) :
    invoke ⟨"c", "C", 0⟩ #[.i64 keyWire, .i64 messageWire, .i64 sigWire, .i64 contextWire]
        memory table =
      { result := (verify .mlDsa87 key message signature context).map
          (fun _ => some (.i64 Host.Value.fromVoid)), memory, state := table } ∧
      (verify .mlDsa87 key message signature context = .ok () ↔
        key.size = Variant.keySize .mlDsa87 ∧ context.size ≤ 255 ∧
        ∃ decoded, MlDsa.decodeSignature .mlDsa87 signature = some decoded ∧
          MlDsa.verifyDecoded .mlDsa87 key message context decoded = true) :=
  ⟨verify_wire table memory ⟨"c", "C", 0⟩ .mlDsa87 rfl keyWire messageWire sigWire contextWire
      key message signature context readKey readMessage readSig readContext,
    verify_success .mlDsa87 key message signature context⟩

end SorobanLean.Host.GuestMlDsa
