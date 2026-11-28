import Std

namespace SorobanLean.Host.Sha512

/-! SHA-512 as specified in FIPS 180-4, sections 5.1.2 and 6.4.2. -/

private def rotateRight (x n : UInt64) : UInt64 :=
  (x >>> n) ||| (x <<< (64 - n))

private def roundConstants : Vector UInt64 80 :=
  #v[0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
     0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
     0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
     0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
     0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
     0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
     0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
     0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
     0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
     0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
     0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
     0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
     0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
     0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
     0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
     0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
     0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
     0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
     0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
     0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817]

private abbrev HashState := Vector UInt64 8

private def hashRound (state : HashState) (constant word : UInt64) : HashState :=
  let a := state[0]
  let b := state[1]
  let c := state[2]
  let d := state[3]
  let e := state[4]
  let f := state[5]
  let g := state[6]
  let h := state[7]
  let sigma1 := rotateRight e 14 ^^^ rotateRight e 18 ^^^ rotateRight e 41
  let choose := (e &&& f) ^^^ ((~~~e) &&& g)
  let temp1 := h + sigma1 + choose + constant + word
  let sigma0 := rotateRight a 28 ^^^ rotateRight a 34 ^^^ rotateRight a 39
  let majority := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
  let temp2 := sigma0 + majority
  #v[temp1 + temp2, a, b, c, d + temp1, e, f, g]

private def scheduleStep (words : Vector UInt64 16) : Vector UInt64 16 :=
  let a := words[1]
  let b := words[14]
  let sigma0 := rotateRight a 1 ^^^ rotateRight a 8 ^^^ (a >>> 7)
  let sigma1 := rotateRight b 19 ^^^ rotateRight b 61 ^^^ (b >>> 6)
  Vector.ofFn fun i =>
    if h : i.val + 1 < 16 then words[i.val + 1] else words[0] + sigma0 + words[9] + sigma1

private def compress (state : HashState) (bytes : Vector UInt8 128) : HashState :=
  let words : Vector UInt64 16 := Vector.ofFn fun i =>
    Fin.foldl 8 (fun word j =>
      have inside : i.val * 8 + j.val < 128 := by
        have := i.isLt
        have := j.isLt
        omega
      (word <<< 8) ||| bytes[i.val * 8 + j.val].toUInt64) 0
  let (result, _) := roundConstants.toList.foldl
    (fun (state, words) k => (hashRound state k words[0], scheduleStep words)) (state, words)
  Vector.ofFn fun i => state[i] + result[i]

private def initial : HashState :=
  #v[0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
     0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179]

/-- Number of 128-byte blocks needed for the message, a marker byte, and sixteen length bytes. -/
def blockCount (messageSize : Nat) : Nat :=
  (messageSize + 16) / 128 + 1

/-- Byte offset at which the sixteen-byte big-endian bit length starts. -/
def lengthOffset (messageSize : Nat) : Nat :=
  blockCount messageSize * 128 - 16

theorem marker_lt_lengthOffset (messageSize : Nat) : messageSize < lengthOffset messageSize := by
  unfold lengthOffset blockCount
  omega

theorem lengthOffset_add_sixteen (messageSize : Nat) :
    lengthOffset messageSize + 16 = blockCount messageSize * 128 := by
  unfold lengthOffset blockCount
  omega

theorem padding_minimal (messageSize blocks : Nat)
    (fits : messageSize + 17 ≤ blocks * 128) : blockCount messageSize ≤ blocks := by
  unfold blockCount
  omega

/-- The padded message is accessed directly when assembling blocks. The length field
is the low 128 bits of the bit length, so this agrees with FIPS 180-4 on its input
domain of messages shorter than 2^128 bits. -/
def paddedByte (message : ByteArray) (i : Fin (blockCount message.size * 128)) : UInt8 :=
  if h : i.val < message.size then message[i.val]
  else if i.val = message.size then 0x80
  else if i.val < lengthOffset message.size then 0
  else UInt8.ofNat ((message.size * 8) / 256 ^ (15 - (i.val - lengthOffset message.size)))

theorem paddedByte_message (message : ByteArray) (i : Fin (blockCount message.size * 128))
    (h : i.val < message.size) : paddedByte message i = message[i.val] := by
  simp [paddedByte, h]

theorem paddedByte_marker (message : ByteArray) (i : Fin (blockCount message.size * 128))
    (h : i.val = message.size) : paddedByte message i = 0x80 := by
  simp [paddedByte, h]

theorem paddedByte_zero (message : ByteArray) (i : Fin (blockCount message.size * 128))
    (afterMarker : message.size < i.val) (beforeLength : i.val < lengthOffset message.size) :
    paddedByte message i = 0 := by
  have h₁ : ¬ i.val < message.size := by omega
  have h₂ : i.val ≠ message.size := by omega
  simp [paddedByte, h₁, h₂, beforeLength]

theorem paddedByte_length (message : ByteArray) (i : Fin (blockCount message.size * 128))
    (h : lengthOffset message.size ≤ i.val) :
    paddedByte message i =
      UInt8.ofNat ((message.size * 8) / 256 ^ (15 - (i.val - lengthOffset message.size))) := by
  have marker := marker_lt_lengthOffset message.size
  have h₁ : ¬ i.val < message.size := by omega
  have h₂ : i.val ≠ message.size := by omega
  simp [paddedByte, h₁, h₂, Nat.not_lt_of_ge h]

private def block (message : ByteArray) (index : Fin (blockCount message.size)) : Vector UInt8 128 :=
  Vector.ofFn fun i =>
    paddedByte message ⟨index.val * 128 + i.val, by have := index.isLt; have := i.isLt; omega⟩

/-- A SHA-512 digest in big-endian byte order, with its width in the type. -/
def digestVector (message : ByteArray) : Vector UInt8 64 :=
  let result := Fin.foldl (blockCount message.size)
    (fun state index => compress state (block message index)) initial
  Vector.ofFn fun i =>
    have hi : i.val / 8 < 8 := by have := i.isLt; omega
    (result[i.val / 8] >>> UInt64.ofNat (8 * (7 - i.val % 8))).toUInt8

/-- The SHA-512 digest of a byte string. -/
def digest (message : ByteArray) : ByteArray :=
  ⟨(digestVector message).toArray⟩

@[simp] theorem digest_size (message : ByteArray) : (digest message).size = 64 := by
  exact (digestVector message).size_toArray

end SorobanLean.Host.Sha512
