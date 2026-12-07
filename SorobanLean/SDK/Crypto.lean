import SorobanLean.Host.Ecdsa
import SorobanLean.Host.Ed25519
import SorobanLean.Host.Error
import SorobanLean.Host.Keccak256
import SorobanLean.Host.ScalarField
import SorobanLean.Host.Sha256
import SorobanLean.SDK.Bytes

namespace SorobanLean.SDK.Crypto

open SorobanLean.Host

inductive HashAlgorithm where
  | sha256 | keccak256

def HashAlgorithm.digest : HashAlgorithm → ByteArray → ByteArray
  | .sha256 => Sha256.digest
  | .keccak256 => Keccak256.digest

@[simp] theorem HashAlgorithm.digest_size (algorithm : HashAlgorithm) (input : ByteArray) :
    (algorithm.digest input).size = 32 := by
  cases algorithm <;> simp [HashAlgorithm.digest, Sha256.digest_size, Keccak256.digest_size]

/-- Decoded semantics of the digest returned by the SDK's trusted hash wrappers. -/
def hash (algorithm : HashAlgorithm) (input : ByteArray) : BytesN 32 :=
  ⟨algorithm.digest input, HashAlgorithm.digest_size algorithm input, by decide⟩

def sha256 (input : ByteArray) : BytesN 32 := hash .sha256 input
def keccak256 (input : ByteArray) : BytesN 32 := hash .keccak256 input

@[simp] theorem sha256_bytes (input : ByteArray) : (sha256 input).bytes = Sha256.digest input := rfl
@[simp] theorem keccak256_bytes (input : ByteArray) : (keccak256 input).bytes = Keccak256.digest input := rfl

def ed25519_verify (publicKey : BytesN 32) (message : ByteArray) (signature : BytesN 64) :
    Except HostError Unit :=
  match Ed25519.decodeKey publicKey.bytes with
  | none => .error (.hostError 5 2)
  | some key =>
    if Ed25519.verifyStrict key message signature.bytes then .ok () else .error (.hostError 5 2)

theorem ed25519_verify_spec (publicKey : BytesN 32) (message : ByteArray) (signature : BytesN 64) :
    ed25519_verify publicKey message signature = .ok () ↔
      ∃ decoded, Ed25519.decodeKey publicKey.bytes = some decoded ∧
        Ed25519.verifyStrict decoded message signature.bytes = true := by
  unfold ed25519_verify
  cases h : Ed25519.decodeKey publicKey.bytes with
  | none => simp
  | some decoded => cases hv : Ed25519.verifyStrict decoded message signature.bytes <;> simp

namespace Hazmat

/-- Decoded CryptoHazmat inputs carry fixed widths, without asserting digest provenance. -/
def secp256k1_recover (digest : BytesN 32) (signature : BytesN 64) (recoveryId : UInt32) :
    Except HostError (BytesN 65) :=
  match recovered : Ecdsa.recoverSecp256k1 digest.bytes signature.bytes recoveryId.toNat with
  | .error error => .error (HostError.ofEcdsaError error)
  | .ok key => .ok ⟨key, Ecdsa.recovered_key_size _ _ _ _ recovered, by decide⟩

theorem secp256k1_recover_bytes (digest : BytesN 32) (signature : BytesN 64) (recoveryId : UInt32) :
    (secp256k1_recover digest signature recoveryId).map BytesN.bytes =
      (Ecdsa.recoverSecp256k1 digest.bytes signature.bytes recoveryId.toNat).mapError
        HostError.ofEcdsaError := by
  unfold secp256k1_recover
  split
  · rename_i error h; rw [h]; rfl
  · rename_i key h; change Except.ok key = _; rw [h]; rfl

def secp256r1_verify (publicKey : BytesN 65) (digest : BytesN 32) (signature : BytesN 64) :
    Except HostError Unit :=
  (Ecdsa.verifySecp256r1 publicKey.bytes digest.bytes signature.bytes).mapError
    HostError.ofEcdsaError

theorem secp256r1_verify_spec (publicKey : BytesN 65) (digest : BytesN 32) (signature : BytesN 64) :
    secp256r1_verify publicKey digest signature = .ok () ↔
      Ecdsa.verifySecp256r1 publicKey.bytes digest.bytes signature.bytes = .ok () := by
  unfold secp256r1_verify
  cases Ecdsa.verifySecp256r1 publicKey.bytes digest.bytes signature.bytes <;> simp [Except.mapError]

end Hazmat

/-! ### BLS12-381 & BN254 Scalar Field (`Fr`) Wrappers -/

def ofScalarInversionError : ScalarField.InversionError → HostError
  | .invalidInput => .hostError 5 2
  | .internalError => .hostError 5 7

private def frInv (field : ScalarField.Field) (input : Host.Math.Word) :
    Except HostError Host.Math.Word :=
  (ScalarField.inv field input).mapError ofScalarInversionError

private theorem fr_inv_spec (field : ScalarField.Field) (input result : Host.Math.Word)
    (h : frInv field input = .ok result) :
    (ScalarField.residue field input * result.toNat) % field.modulus = 1 ∧
      result.toNat < field.modulus := by
  unfold frInv at h
  cases hi : ScalarField.inv field input with
  | error _ => simp [hi, Except.mapError] at h
  | ok w => simp [hi, Except.mapError] at h; subst h; exact ScalarField.inv_spec field input w hi

private theorem fr_inv_zero (field : ScalarField.Field) (input : Host.Math.Word)
    (h : ScalarField.residue field input = 0) :
    frInv field input = .error (.hostError 5 2) := by
  simp [frInv, ScalarField.inv_zero field input h, Except.mapError, ofScalarInversionError]

def bls12_381_fr_add (lhs rhs : Host.Math.Word) : Host.Math.Word := ScalarField.add .bls12_381 lhs rhs
def bls12_381_fr_sub (lhs rhs : Host.Math.Word) : Host.Math.Word := ScalarField.sub .bls12_381 lhs rhs
def bls12_381_fr_mul (lhs rhs : Host.Math.Word) : Host.Math.Word := ScalarField.mul .bls12_381 lhs rhs
def bls12_381_fr_pow (base : Host.Math.Word) (exponent : BitVec 64) : Host.Math.Word :=
  ScalarField.pow .bls12_381 base exponent
def bls12_381_fr_inv (input : Host.Math.Word) : Except HostError Host.Math.Word :=
  frInv .bls12_381 input

theorem bls12_381_fr_add_spec (lhs rhs : Host.Math.Word) :
    (bls12_381_fr_add lhs rhs).toNat =
      (ScalarField.residue .bls12_381 lhs + ScalarField.residue .bls12_381 rhs) %
        ScalarField.Field.modulus .bls12_381 := ScalarField.add_spec .bls12_381 lhs rhs

theorem bls12_381_fr_sub_spec (lhs rhs : Host.Math.Word) :
    (bls12_381_fr_sub lhs rhs).toNat =
      (ScalarField.residue .bls12_381 lhs + ScalarField.Field.modulus .bls12_381 -
        ScalarField.residue .bls12_381 rhs) % ScalarField.Field.modulus .bls12_381 :=
  ScalarField.sub_spec .bls12_381 lhs rhs

theorem bls12_381_fr_mul_spec (lhs rhs : Host.Math.Word) :
    (bls12_381_fr_mul lhs rhs).toNat =
      (ScalarField.residue .bls12_381 lhs * ScalarField.residue .bls12_381 rhs) %
        ScalarField.Field.modulus .bls12_381 := ScalarField.mul_spec .bls12_381 lhs rhs

theorem bls12_381_fr_pow_spec (base : Host.Math.Word) (exponent : BitVec 64) :
    (bls12_381_fr_pow base exponent).toNat =
      base.toNat ^ exponent.toNat % ScalarField.Field.modulus .bls12_381 :=
  ScalarField.pow_spec .bls12_381 base exponent

theorem bls12_381_fr_inv_spec (input result : Host.Math.Word)
    (h : bls12_381_fr_inv input = .ok result) :
    (ScalarField.residue .bls12_381 input * result.toNat) % ScalarField.Field.modulus .bls12_381 = 1 ∧
      result.toNat < ScalarField.Field.modulus .bls12_381 := fr_inv_spec .bls12_381 input result h

theorem bls12_381_fr_inv_zero (input : Host.Math.Word)
    (h : ScalarField.residue .bls12_381 input = 0) :
    bls12_381_fr_inv input = .error (.hostError 5 2) := fr_inv_zero .bls12_381 input h

def bn254_fr_add (lhs rhs : Host.Math.Word) : Host.Math.Word := ScalarField.add .bn254 lhs rhs
def bn254_fr_sub (lhs rhs : Host.Math.Word) : Host.Math.Word := ScalarField.sub .bn254 lhs rhs
def bn254_fr_mul (lhs rhs : Host.Math.Word) : Host.Math.Word := ScalarField.mul .bn254 lhs rhs
def bn254_fr_pow (base : Host.Math.Word) (exponent : BitVec 64) : Host.Math.Word :=
  ScalarField.pow .bn254 base exponent
def bn254_fr_inv (input : Host.Math.Word) : Except HostError Host.Math.Word := frInv .bn254 input

theorem bn254_fr_add_spec (lhs rhs : Host.Math.Word) :
    (bn254_fr_add lhs rhs).toNat =
      (ScalarField.residue .bn254 lhs + ScalarField.residue .bn254 rhs) %
        ScalarField.Field.modulus .bn254 := ScalarField.add_spec .bn254 lhs rhs

theorem bn254_fr_sub_spec (lhs rhs : Host.Math.Word) :
    (bn254_fr_sub lhs rhs).toNat =
      (ScalarField.residue .bn254 lhs + ScalarField.Field.modulus .bn254 -
        ScalarField.residue .bn254 rhs) % ScalarField.Field.modulus .bn254 :=
  ScalarField.sub_spec .bn254 lhs rhs

theorem bn254_fr_mul_spec (lhs rhs : Host.Math.Word) :
    (bn254_fr_mul lhs rhs).toNat =
      (ScalarField.residue .bn254 lhs * ScalarField.residue .bn254 rhs) %
        ScalarField.Field.modulus .bn254 := ScalarField.mul_spec .bn254 lhs rhs

theorem bn254_fr_pow_spec (base : Host.Math.Word) (exponent : BitVec 64) :
    (bn254_fr_pow base exponent).toNat =
      base.toNat ^ exponent.toNat % ScalarField.Field.modulus .bn254 :=
  ScalarField.pow_spec .bn254 base exponent

theorem bn254_fr_inv_spec (input result : Host.Math.Word) (h : bn254_fr_inv input = .ok result) :
    (ScalarField.residue .bn254 input * result.toNat) % ScalarField.Field.modulus .bn254 = 1 ∧
      result.toNat < ScalarField.Field.modulus .bn254 := fr_inv_spec .bn254 input result h

theorem bn254_fr_inv_zero (input : Host.Math.Word)
    (h : ScalarField.residue .bn254 input = 0) :
    bn254_fr_inv input = .error (.hostError 5 2) := fr_inv_zero .bn254 input h

end SorobanLean.SDK.Crypto
