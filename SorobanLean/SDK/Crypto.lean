import SorobanLean.Host.GuestEcdsa
import SorobanLean.Host.GuestEd25519
import SorobanLean.Host.GuestHash
import SorobanLean.SDK.Bytes

namespace SorobanLean.SDK.Crypto

open SorobanLean.Host

/-- Decoded semantics of the digest returned by the SDK's trusted hash wrappers. -/
def hash (algorithm : GuestHash.Algorithm) (input : ByteArray) : BytesN 32 :=
  ⟨algorithm.digest input, GuestHash.digest_size algorithm input, by decide⟩

def sha256 (input : ByteArray) : BytesN 32 := hash .sha256 input

def keccak256 (input : ByteArray) : BytesN 32 := hash .keccak256 input

@[simp] theorem sha256_bytes (input : ByteArray) : (sha256 input).bytes = Sha256.digest input := rfl

@[simp] theorem keccak256_bytes (input : ByteArray) :
    (keccak256 input).bytes = Keccak256.digest input := rfl

def ed25519_verify (publicKey : BytesN 32) (message : ByteArray) (signature : BytesN 64) :
    Except SorobanLean.Wasm.Trap Unit :=
  GuestEd25519.verify publicKey.bytes message signature.bytes

theorem ed25519_verify_spec (publicKey : BytesN 32) (message : ByteArray) (signature : BytesN 64) :
    ed25519_verify publicKey message signature = .ok () ↔
      ∃ decoded, Ed25519.decodeKey publicKey.bytes = some decoded ∧
        Ed25519.verifyStrict decoded message signature.bytes = true :=
  GuestEd25519.verify_success _ _ _

namespace Hazmat

/-- Decoded CryptoHazmat inputs carry fixed widths, without asserting digest provenance. -/
def secp256k1_recover (digest : BytesN 32) (signature : BytesN 64) (recoveryId : UInt32) :
    Except SorobanLean.Wasm.Trap (BytesN 65) :=
  match recovered : Ecdsa.recoverSecp256k1 digest.bytes signature.bytes recoveryId.toNat with
  | .error error => .error (GuestEcdsa.cryptographicTrap error)
  | .ok key => .ok ⟨key, Ecdsa.recovered_key_size _ _ _ _ recovered, by decide⟩

theorem secp256k1_recover_bytes (digest : BytesN 32) (signature : BytesN 64) (recoveryId : UInt32) :
    (secp256k1_recover digest signature recoveryId).map BytesN.bytes =
      (Ecdsa.recoverSecp256k1 digest.bytes signature.bytes recoveryId.toNat).mapError
        GuestEcdsa.cryptographicTrap := by
  unfold secp256k1_recover
  split
  · rename_i error h
    rw [h]
    rfl
  · rename_i key h
    change Except.ok key = _
    rw [h]
    rfl

def secp256r1_verify (publicKey : BytesN 65) (digest : BytesN 32) (signature : BytesN 64) :
    Except SorobanLean.Wasm.Trap Unit :=
  (Ecdsa.verifySecp256r1 publicKey.bytes digest.bytes signature.bytes).mapError
    GuestEcdsa.cryptographicTrap

theorem secp256r1_verify_spec (publicKey : BytesN 65) (digest : BytesN 32) (signature : BytesN 64) :
    secp256r1_verify publicKey digest signature = .ok () ↔
      Ecdsa.verifySecp256r1 publicKey.bytes digest.bytes signature.bytes = .ok () := by
  unfold secp256r1_verify
  cases Ecdsa.verifySecp256r1 publicKey.bytes digest.bytes signature.bytes <;>
    simp [Except.mapError]

end Hazmat

end SorobanLean.SDK.Crypto
