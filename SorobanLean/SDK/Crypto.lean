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

end SorobanLean.SDK.Crypto
