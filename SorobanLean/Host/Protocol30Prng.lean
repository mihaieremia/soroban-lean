import SorobanLean.Host.ChaCha20

namespace SorobanLean.Host.Protocol30Prng

open ChaCha20 (Seed Rng derive fromSeed)

private def rotateRight (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def roundConstants : Vector UInt32 64 :=
  #v[0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
     0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
     0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
     0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
     0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
     0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
     0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
     0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

private abbrev HashState := Vector UInt32 8

private def hashRound (state : HashState) (constant word : UInt32) : HashState :=
  let a := state[0]
  let b := state[1]
  let c := state[2]
  let d := state[3]
  let e := state[4]
  let f := state[5]
  let g := state[6]
  let h := state[7]
  let sigma1 := rotateRight e 6 ^^^ rotateRight e 11 ^^^ rotateRight e 25
  let choose := (e &&& f) ^^^ ((~~~e) &&& g)
  let temp1 := h + sigma1 + choose + constant + word
  let sigma0 := rotateRight a 2 ^^^ rotateRight a 13 ^^^ rotateRight a 22
  let majority := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
  let temp2 := sigma0 + majority
  #v[temp1 + temp2, a, b, c, d + temp1, e, f, g]

private def scheduleStep (words : Vector UInt32 16) : Vector UInt32 16 :=
  let a := words[1]
  let b := words[14]
  let sigma0 := rotateRight a 7 ^^^ rotateRight a 18 ^^^ (a >>> 3)
  let sigma1 := rotateRight b 17 ^^^ rotateRight b 19 ^^^ (b >>> 10)
  Vector.ofFn fun i =>
    if h : i.val + 1 < 16 then words[i.val + 1] else words[0] + sigma0 + words[9] + sigma1

private def compress (state : HashState) (bytes : Vector UInt8 64) : HashState :=
  let words : Vector UInt32 16 := Vector.ofFn fun i =>
    let j := i.val * 4
    have hj : j + 3 < 64 := by have := i.isLt; dsimp [j]; omega
    (bytes[j].toUInt32 <<< 24) ||| (bytes[j + 1].toUInt32 <<< 16) |||
      (bytes[j + 2].toUInt32 <<< 8) ||| bytes[j + 3].toUInt32
  let (result, _) := roundConstants.toList.foldl
    (fun (state, words) k => (hashRound state k words[0], scheduleStep words)) (state, words)
  Vector.ofFn fun i => state[i] + result[i]

/-- SHA-256 for the two HMAC messages used here. Each has a 64-byte padded key
block and a 32-byte seed or digest, making its unpadded length 768 bits. -/
private def hash96 (keyBlock : Vector UInt8 64) (message : Seed) : Seed :=
  let initial : HashState :=
    #v[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c,
       0x1f83d9ab, 0x5be0cd19]
  let tail : Vector UInt8 64 := Vector.ofFn fun i =>
    if h : i.val < 32 then message[i.val]
    else if i.val == 32 then 0x80
    else if i.val == 62 then 0x03
    else 0
  let digest := compress (compress initial keyBlock) tail
  Vector.ofFn fun i =>
    have hi : i.val / 4 < 8 := by have := i.isLt; omega
    (digest[i.val / 4] >>> UInt32.ofNat (8 * (3 - i.val % 4))).toUInt8

/-- Public Network ID used as the protocol's fixed HMAC key. -/
def seedSalt : Seed :=
  #v[0x7a, 0xc3, 0x39, 0x97, 0x54, 0x4e, 0x31, 0x75, 0xd2, 0x66, 0xbd, 0x02, 0x24, 0x39, 0xb2, 0x2c,
     0xdb, 0x16, 0x50, 0x8c, 0x01, 0x16, 0x3f, 0x26, 0xe5, 0xcb, 0x2a, 0x3e, 0x10, 0x45, 0xa9, 0x79]

private def hmacPad (pad : UInt8) : Vector UInt8 64 :=
  Vector.ofFn fun i => if h : i.val < 32 then seedSalt[i.val] ^^^ pad else pad

/-- HMAC-SHA256 keyed with the network ID, as in unbias_prng_seed. -/
def unbiasSeed (seed : Seed) : Seed :=
  hash96 (hmacPad 0x5c) (hash96 (hmacPad 0x36) seed)

/-- The random stream replacement performed by successful prng_reseed. -/
def reseed (seed : Seed) : Rng := fromSeed (unbiasSeed seed)

structure BaseSetup where
  base : Rng
  auth : Rng
  test : Rng

/-- Two raw child draws are consumed by base initialization in every host build. -/
def setupBase (seed : Seed) : BaseSetup :=
  let (auth, afterAuth) := derive (reseed seed)
  let (test, base) := derive afterAuth
  { base, auth, test }

@[simp] theorem reseed_wordPos (seed : Seed) : (reseed seed).wordPos.val = 0 := rfl

@[simp] theorem setupBase_wordPos (seed : Seed) : (setupBase seed).base.wordPos.val = 16 := rfl

@[simp] theorem setupBase_auth_wordPos (seed : Seed) : (setupBase seed).auth.wordPos.val = 0 := rfl

@[simp] theorem setupBase_test_wordPos (seed : Seed) : (setupBase seed).test.wordPos.val = 0 := rfl

/-- The PRNG component of the lazy frame draw. The host context owns the
optional stream, error propagation, and metering around this transition. -/
def forFrame (base : Rng) (frame : Option Rng) : Rng × Rng :=
  match frame with
  | some rng => (rng, base)
  | none => derive base

@[simp] theorem forFrame_existing (base rng : Rng) :
    forFrame base (some rng) = (rng, base) := rfl

@[simp] theorem forFrame_base_wordPos (base : Rng) :
    (forFrame base none).2.wordPos.val = (base.wordPos.val + 8) % ChaCha20.wordPeriod := rfl

end SorobanLean.Host.Protocol30Prng
