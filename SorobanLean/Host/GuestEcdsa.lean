import SorobanLean.Host.Ecdsa
import SorobanLean.Host.GuestObjects
import SorobanLean.Wasm.SorobanMeta

namespace SorobanLean.Host.GuestEcdsa

open SorobanLean.Wasm
open GuestObjects (Table Word readBytesArgument)

inductive Operation where
  | recoverKeySecp256k1 | verifySigSecp256r1
  deriving DecidableEq, Repr

def operation (imported : Import) : Option Operation :=
  match imported.moduleName, imported.fieldName with
  | "c", "2" => some .recoverKeySecp256k1
  | "c", "3" => some .verifySigSecp256r1
  | _, _ => none

def supports (imported : Import) : Bool := (operation imported).isSome

def linkImport (wasm : Module) (imported : Import) : Except Trap Unit := do
  let some op := operation imported | throw .unsupportedImport
  if op = .verifySigSecp256r1 then
    let version ← (SorobanMeta.check wasm).mapError fun error =>
      .hostError error.scError.1 error.scError.2
    if version.protocol < 21 then throw (.hostError 1 6)
  let some signature := wasm.types[imported.typeIndex]? | throw .badIndex
  unless signature.params == #[.i64, .i64, .i64] && signature.result == some .i64 do
    throw .typeMismatch

def cryptographicTrap : Ecdsa.Error → Trap
  | .invalidInput => .hostError 5 2
  | .unexpectedDigestSize => .hostError 4 9

def readRecoveryId (wire : Word) : Except Trap (BitVec 32) :=
  (GuestObjects.readU32 wire).mapError fun _ => GuestObjects.invalidValue

private def execute (table : Table) : Operation → List Wasm.Value → Except Trap (Word × Table)
  | .recoverKeySecp256k1, [.i64 digest, .i64 signature, .i64 recoveryId] => do
    let digest ← readBytesArgument table digest
    let signature ← readBytesArgument table signature
    let recoveryId ← readRecoveryId recoveryId
    let key ← (Ecdsa.recoverSecp256k1 digest signature recoveryId.toNat).mapError cryptographicTrap
    GuestObjects.alloc table (.bytes key)
  | .verifySigSecp256r1, [.i64 publicKey, .i64 digest, .i64 signature] => do
    let publicKey ← readBytesArgument table publicKey
    let digest ← readBytesArgument table digest
    let signature ← readBytesArgument table signature
    (Ecdsa.verifySecp256r1 publicKey digest signature).mapError cryptographicTrap
    return (Host.Value.fromVoid, table)
  | _, _ => .error .typeMismatch

def invoke : VM.Host Table := fun imported args memory table =>
  let result : Except Trap (Word × Table) := match operation imported with
    | none => .error .unsupportedImport
    | some op => execute table op args.toList
  match result with
  | .error error => { result := .error error, memory, state := table }
  | .ok (wire, next) => { result := .ok (some (.i64 wire)), memory, state := next }

@[simp] theorem readRecoveryId_fromU32 (id : BitVec 32) :
    readRecoveryId (Host.Value.fromU32 id) = .ok id := by
  simp [readRecoveryId, GuestObjects.readU32, Host.Value.fromU32, Host.Value.tryU32, Except.mapError, Pure.pure, Except.pure]

theorem recover_key_ecdsa_secp256k1_wire (table : Table) (memory : Option MemoryState)
    (digestWire signatureWire idWire : Word) (digest sig key : ByteArray) (id : BitVec 32)
    (readDigest : readBytesArgument table digestWire = .ok digest)
    (readSignature : readBytesArgument table signatureWire = .ok sig)
    (readId : readRecoveryId idWire = .ok id)
    (recovered : Ecdsa.recoverSecp256k1 digest sig id.toNat = .ok key)
    (capacity : table.size < 2^31) :
    invoke ⟨"c", "2", 0⟩ #[.i64 digestWire, .i64 signatureWire, .i64 idWire] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 72)))
        memory, state := table.push (.bytes key) } := by
  simp [invoke, operation, execute, readDigest, readSignature, readId, recovered, Except.mapError,
    GuestObjects.alloc, capacity, GuestObjects.Object.tag, Bind.bind, Except.bind]

theorem verify_sig_ecdsa_secp256r1_wire (table : Table) (memory : Option MemoryState)
    (keyWire digestWire signatureWire : Word) (key digest sig : ByteArray)
    (readKey : readBytesArgument table keyWire = .ok key)
    (readDigest : readBytesArgument table digestWire = .ok digest)
    (readSignature : readBytesArgument table signatureWire = .ok sig)
    (verified : Ecdsa.verifySecp256r1 key digest sig = .ok ()) :
    invoke ⟨"c", "3", 0⟩ #[.i64 keyWire, .i64 digestWire, .i64 signatureWire] memory table =
      { result := .ok (some (.i64 Host.Value.fromVoid)), memory, state := table } := by
  simp [invoke, operation, execute, readKey, readDigest, readSignature, verified, Except.mapError,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem recover_key_ecdsa_secp256k1_error (table : Table) (memory : Option MemoryState)
    (digestWire signatureWire idWire : Word) (digest sig : ByteArray) (id : BitVec 32)
    (error : Ecdsa.Error)
    (readDigest : readBytesArgument table digestWire = .ok digest)
    (readSignature : readBytesArgument table signatureWire = .ok sig)
    (readId : readRecoveryId idWire = .ok id)
    (rejected : Ecdsa.recoverSecp256k1 digest sig id.toNat = .error error) :
    invoke ⟨"c", "2", 0⟩ #[.i64 digestWire, .i64 signatureWire, .i64 idWire] memory table =
      { result := .error (cryptographicTrap error), memory, state := table } := by
  simp [invoke, operation, execute, readDigest, readSignature, readId, rejected, Except.mapError,
    Bind.bind, Except.bind]

theorem verify_sig_ecdsa_secp256r1_error (table : Table) (memory : Option MemoryState)
    (keyWire digestWire signatureWire : Word) (key digest sig : ByteArray) (error : Ecdsa.Error)
    (readKey : readBytesArgument table keyWire = .ok key)
    (readDigest : readBytesArgument table digestWire = .ok digest)
    (readSignature : readBytesArgument table signatureWire = .ok sig)
    (rejected : Ecdsa.verifySecp256r1 key digest sig = .error error) :
    invoke ⟨"c", "3", 0⟩ #[.i64 keyWire, .i64 digestWire, .i64 signatureWire] memory table =
      { result := .error (cryptographicTrap error), memory, state := table } := by
  simp [invoke, operation, execute, readKey, readDigest, readSignature, rejected, Except.mapError,
    Bind.bind, Except.bind]

/-!
Pinned imports `c/2` and `c/3`, with no `operation` hypothesis. The VM result is
`Ecdsa.recoverSecp256k1` or `Ecdsa.verifySecp256r1` on both outcomes. Those Lean
functions, via `recoverSecp256k1_spec` and `verifySecp256r1_spec`, are the
specification. Nothing here equates them to a pinned Rust crate. Resource
charges are outside.
-/

theorem recover_key_ecdsa_secp256k1_import (table : Table) (memory : Option MemoryState)
    (digestWire signatureWire idWire : Word) (digest sig : ByteArray) (id : BitVec 32)
    (readDigest : readBytesArgument table digestWire = .ok digest)
    (readSignature : readBytesArgument table signatureWire = .ok sig)
    (readId : readRecoveryId idWire = .ok id) :
    (invoke ⟨"c", "2", 0⟩ #[.i64 digestWire, .i64 signatureWire, .i64 idWire] memory table =
      match (Ecdsa.recoverSecp256k1 digest sig id.toNat).mapError cryptographicTrap with
      | .error trap => { result := .error trap, memory, state := table }
      | .ok key =>
        match GuestObjects.alloc table (.bytes key) with
        | .error trap => { result := .error trap, memory, state := table }
        | .ok (wire, next) => { result := .ok (some (.i64 wire)), memory, state := next }) ∧
    (∀ output, Ecdsa.recoverSecp256k1 digest sig id.toNat = .ok output ↔
      id.toNat < 4 ∧ digest.size = 32 ∧ ∃ parsed ephemeral x y,
        Ecdsa.decodeSignature .secp256k1 sig = some parsed ∧
        Ecdsa.decompress (Ecdsa.recoveryX parsed id.toNat) (id.toNat % 2) = some ephemeral ∧
        Ecdsa.recoveryPoint parsed (Ecdsa.readBigEndian digest) ephemeral = .affine x y ∧
        Ecdsa.verifies .secp256k1 (.affine x y) (Ecdsa.readBigEndian digest) parsed = true ∧
        output = Ecdsa.encodeUncompressed x y) := by
  refine ⟨?_, fun output => Ecdsa.recoverSecp256k1_spec digest sig output id.toNat⟩
  cases recovered : Ecdsa.recoverSecp256k1 digest sig id.toNat with
  | error error =>
    simpa [recovered, Except.mapError] using
      recover_key_ecdsa_secp256k1_error table memory digestWire signatureWire idWire digest sig id
        error readDigest readSignature readId recovered
  | ok key =>
    by_cases capacity : table.size < 2^31
    · have allocated : GuestObjects.alloc table (.bytes key) =
          .ok (GuestObjects.reference table.size 72, table.push (.bytes key)) := by
        simp [GuestObjects.alloc, capacity, GuestObjects.Object.tag]
      simpa [recovered, allocated, Except.mapError] using
        recover_key_ecdsa_secp256k1_wire table memory digestWire signatureWire idWire digest sig key
          id readDigest readSignature readId recovered capacity
    · have allocated : GuestObjects.alloc table (.bytes key) = .error .resourceLimit := by
        simp [GuestObjects.alloc, capacity]
      simp [invoke, operation, execute, readDigest, readSignature, readId, recovered, allocated,
        Except.mapError, Bind.bind, Except.bind]

theorem verify_sig_ecdsa_secp256r1_import (table : Table) (memory : Option MemoryState)
    (keyWire digestWire signatureWire : Word) (key digest sig : ByteArray)
    (readKey : readBytesArgument table keyWire = .ok key)
    (readDigest : readBytesArgument table digestWire = .ok digest)
    (readSignature : readBytesArgument table signatureWire = .ok sig) :
    (invoke ⟨"c", "3", 0⟩ #[.i64 keyWire, .i64 digestWire, .i64 signatureWire] memory table =
      { result := ((Ecdsa.verifySecp256r1 key digest sig).mapError cryptographicTrap).map
          (fun _ => some (.i64 Host.Value.fromVoid)),
        memory, state := table }) ∧
    (Ecdsa.verifySecp256r1 key digest sig = .ok () ↔
      digest.size = 32 ∧ ∃ decodedKey decodedSig,
        Ecdsa.decodeUncompressed .secp256r1 key = some decodedKey ∧
        Ecdsa.decodeSignature .secp256r1 sig = some decodedSig ∧
        ∃ x y, Ecdsa.verificationPoint .secp256r1 decodedKey (Ecdsa.readBigEndian digest)
            decodedSig = .affine x y ∧
          x % Ecdsa.Curve.secp256r1.order = decodedSig.r) := by
  refine ⟨?_, Ecdsa.verifySecp256r1_spec key digest sig⟩
  cases verified : Ecdsa.verifySecp256r1 key digest sig with
  | ok value =>
    cases value
    simp [Except.mapError, Except.map]
    exact verify_sig_ecdsa_secp256r1_wire table memory keyWire digestWire signatureWire
      key digest sig readKey readDigest readSignature verified
  | error error =>
    simp [Except.mapError, Except.map]
    exact verify_sig_ecdsa_secp256r1_error table memory keyWire digestWire signatureWire
      key digest sig error readKey readDigest readSignature verified

end SorobanLean.Host.GuestEcdsa
