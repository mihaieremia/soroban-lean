import SorobanLean.Host.ChaCha20
import SorobanLean.Host.Sha256

namespace SorobanLean.Host.Protocol30Prng

open ChaCha20 (Seed Rng derive fromSeed)

private def hash96 (keyBlock : Vector UInt8 64) (message : Seed) : Seed :=
  Sha256.digestVector ⟨(keyBlock ++ message).toArray⟩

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
