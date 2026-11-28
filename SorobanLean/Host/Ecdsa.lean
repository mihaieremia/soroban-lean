import SorobanLean.Host.ScalarField

namespace SorobanLean.Host.Ecdsa

inductive Point where
  | infinity
  | affine (x y : Nat)
  deriving DecidableEq, Repr

inductive Curve where
  | secp256k1
  | secp256r1
  deriving DecidableEq, Repr

/-- Prime-field moduli from SEC 2, sections 2.4.1 and 2.4.2. -/
def Curve.prime : Curve → Nat
  | .secp256k1 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f
  | .secp256r1 => 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff

def Curve.order : Curve → Nat
  | .secp256k1 => 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141
  | .secp256r1 => 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551

def Curve.a : Curve → Nat
  | .secp256k1 => 0
  | .secp256r1 => Curve.secp256r1.prime - 3

def Curve.b : Curve → Nat
  | .secp256k1 => 7
  | .secp256r1 => 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b

def Curve.generator : Curve → Point
  | .secp256k1 => .affine
      0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798
      0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8
  | .secp256r1 => .affine
      0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296
      0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5

def Curve.rhs (curve : Curve) (x : Nat) : Nat :=
  (x * x * x + curve.a * x + curve.b) % curve.prime

def Curve.ValidCoordinates (curve : Curve) (x y : Nat) : Prop :=
  x < curve.prime ∧ y < curve.prime ∧ (y * y) % curve.prime = curve.rhs x

instance (curve : Curve) (x y : Nat) : Decidable (curve.ValidCoordinates x y) := by
  unfold Curve.ValidCoordinates
  infer_instance

def inverse (prime value : Nat) : Nat :=
  ScalarField.modPow prime value (prime - 2)

theorem inverse_spec (prime value : Nat) :
    inverse prime value = value ^ (prime - 2) % prime :=
  ScalarField.modPow_spec prime value (prime - 2)

private def subMod (modulus a b : Nat) : Nat :=
  (a % modulus + modulus - b % modulus) % modulus

def add (curve : Curve) : Point → Point → Point
  | .infinity, point | point, .infinity => point
  | .affine x₁ y₁, .affine x₂ y₂ =>
    let p := curve.prime
    if x₁ = x₂ ∧ (y₁ + y₂) % p = 0 then .infinity
    else
      let (numerator, denominator) :=
        if x₁ = x₂ then (3 * x₁ * x₁ + curve.a, 2 * y₁)
        else (subMod p y₂ y₁, subMod p x₂ x₁)
      let slope := numerator * inverse p denominator % p
      let x := subMod p (slope * slope) (x₁ + x₂)
      .affine x (subMod p (slope * subMod p x₁ x) y₁)

def mul (curve : Curve) (scalar : Nat) (point : Point) : Point :=
  if scalar = 0 then .infinity
  else
    let half := mul curve (scalar / 2) point
    let doubled := add curve half half
    if scalar % 2 = 0 then doubled else add curve doubled point
termination_by scalar
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

def readBigEndian (bytes : ByteArray) : Nat :=
  bytes.data.foldl (fun acc byte => acc * 256 + byte.toNat) 0

def writeBigEndian (size value : Nat) : ByteArray :=
  ⟨(List.range size).toArray.map fun offset =>
    UInt8.ofNat (value / 256^(size - 1 - offset))⟩

@[simp] theorem writeBigEndian_size (size value : Nat) : (writeBigEndian size value).size = size := by
  simp [writeBigEndian, ByteArray.size]

def decodeUncompressed (curve : Curve) (bytes : ByteArray) : Option Point :=
  if bytes.size = 65 ∧ bytes[0]! = 4 then
    let x := readBigEndian (bytes.extract 1 33)
    let y := readBigEndian (bytes.extract 33 65)
    if curve.ValidCoordinates x y then some (.affine x y) else none
  else none

def encodeUncompressed (x y : Nat) : ByteArray :=
  ByteArray.mk #[4] ++ writeBigEndian 32 x ++ writeBigEndian 32 y

@[simp] theorem encodeUncompressed_size (x y : Nat) : (encodeUncompressed x y).size = 65 := by
  simp only [encodeUncompressed, ByteArray.size_append, writeBigEndian_size]
  rfl

theorem decodeUncompressed_spec (curve : Curve) (bytes : ByteArray) (point : Point) :
    decodeUncompressed curve bytes = some point ↔
      bytes.size = 65 ∧ bytes[0]! = 4 ∧
        ∃ x y, x = readBigEndian (bytes.extract 1 33) ∧
          y = readBigEndian (bytes.extract 33 65) ∧
          curve.ValidCoordinates x y ∧ point = .affine x y := by
  simp only [decodeUncompressed]
  split
  · rename_i shape
    simp only [shape.1, shape.2, true_and]
    split <;> rename_i valid
    · constructor
      · intro decoded
        exact ⟨_, _, rfl, rfl, valid, (Option.some.inj decoded).symm⟩
      · rintro ⟨_, _, rfl, rfl, _, rfl⟩
        rfl
    · simp [valid]
  · rename_i shape
    simp only [reduceCtorEq, false_iff]
    exact fun decoded => shape ⟨decoded.1, decoded.2.1⟩

structure Signature where
  r : Nat
  s : Nat
  deriving DecidableEq, Repr

def Signature.Valid (sig : Signature) (curve : Curve) : Prop :=
  0 < sig.r ∧ sig.r < curve.order ∧ 0 < sig.s ∧ sig.s ≤ curve.order / 2

instance (sig : Signature) (curve : Curve) : Decidable (sig.Valid curve) := by
  unfold Signature.Valid
  infer_instance

def decodeSignature (curve : Curve) (bytes : ByteArray) : Option Signature :=
  let sig := Signature.mk (readBigEndian (bytes.extract 0 32)) (readBigEndian (bytes.extract 32 64))
  if bytes.size = 64 ∧ sig.Valid curve then some sig else none

theorem decodeSignature_spec (curve : Curve) (bytes : ByteArray) (sig : Signature) :
    decodeSignature curve bytes = some sig ↔
      bytes.size = 64 ∧ sig.r = readBigEndian (bytes.extract 0 32) ∧
        sig.s = readBigEndian (bytes.extract 32 64) ∧ sig.Valid curve := by
  let r := readBigEndian (bytes.extract 0 32)
  let s := readBigEndian (bytes.extract 32 64)
  let parsed : Signature := ⟨r, s⟩
  change (if bytes.size = 64 ∧ parsed.Valid curve then some parsed else none) = some sig ↔
    bytes.size = 64 ∧ sig.r = r ∧ sig.s = s ∧ sig.Valid curve
  constructor
  · intro decoded
    split at decoded
    · rename_i valid
      have eq := Option.some.inj decoded
      rw [← eq]
      exact ⟨valid.1, rfl, rfl, valid.2⟩
    · contradiction
  · rintro ⟨size, rEq, sEq, valid⟩
    have eq : sig = parsed := by
      cases sig
      simp only [parsed, Signature.mk.injEq]
      exact ⟨rEq, sEq⟩
    subst sig
    rw [ite_eq_left ⟨size, valid⟩]

def verificationPoint (curve : Curve) (key : Point) (digest : Nat) (sig : Signature) : Point :=
  let w := inverse curve.order sig.s
  add curve (mul curve (digest * w % curve.order) curve.generator)
    (mul curve (sig.r * w % curve.order) key)

def verifies (curve : Curve) (key : Point) (digest : Nat) (sig : Signature) : Bool :=
  match verificationPoint curve key digest sig with
  | .infinity => false
  | .affine x _ => x % curve.order == sig.r

theorem verifies_spec (curve : Curve) (key : Point) (digest : Nat) (sig : Signature) :
    verifies curve key digest sig = true ↔
      ∃ x y, verificationPoint curve key digest sig = .affine x y ∧ x % curve.order = sig.r := by
  unfold verifies
  cases verificationPoint curve key digest sig <;> simp

inductive Error where
  | invalidInput
  | unexpectedDigestSize
  deriving DecidableEq, Repr

def verifySecp256r1 (publicKey digest signature : ByteArray) : Except Error Unit := do
  let some key := decodeUncompressed .secp256r1 publicKey | throw .invalidInput
  let some sig := decodeSignature .secp256r1 signature | throw .invalidInput
  unless digest.size = 32 do throw .unexpectedDigestSize
  unless verifies .secp256r1 key (readBigEndian digest) sig do throw .invalidInput

theorem verifySecp256r1_spec (publicKey digest signature : ByteArray) :
    verifySecp256r1 publicKey digest signature = .ok () ↔
      digest.size = 32 ∧ ∃ key sig,
        decodeUncompressed .secp256r1 publicKey = some key ∧
        decodeSignature .secp256r1 signature = some sig ∧
        ∃ x y, verificationPoint .secp256r1 key (readBigEndian digest) sig = .affine x y ∧
          x % Curve.secp256r1.order = sig.r := by
  cases keyRule : decodeUncompressed .secp256r1 publicKey with
  | none => simp [verifySecp256r1, keyRule, throw]
  | some key =>
    cases sigRule : decodeSignature .secp256r1 signature with
    | none => simp [verifySecp256r1, keyRule, sigRule, throw]
    | some sig =>
      simp [verifySecp256r1, keyRule, sigRule, Bind.bind, Except.bind, Pure.pure, Except.pure,
        throw, verifies_spec]
      split <;> simp_all
      rw [verifies_spec]
      constructor
      · rintro ⟨x, y, affine, residue⟩
        exact ⟨x, ⟨y, affine⟩, residue⟩
      · rintro ⟨x, ⟨y, affine⟩, residue⟩
        exact ⟨x, y, affine, residue⟩

def recoveryX (sig : Signature) (recoveryId : Nat) : Nat :=
  if recoveryId < 2 then sig.r else sig.r + Curve.secp256k1.order

def decompress (x parity : Nat) : Option Point :=
  let curve := Curve.secp256k1
  let root := ScalarField.modPow curve.prime (curve.rhs x) ((curve.prime + 1) / 4)
  let y := if root % 2 = parity then root else curve.prime - root
  if curve.ValidCoordinates x y ∧ y % 2 = parity then some (.affine x y) else none

def recoveryPoint (sig : Signature) (digest : Nat) (ephemeral : Point) : Point :=
  let curve := Curve.secp256k1
  let w := inverse curve.order sig.r
  let u₁ := subMod curve.order 0 (w * digest)
  let u₂ := w * sig.s % curve.order
  add curve (mul curve u₁ curve.generator) (mul curve u₂ ephemeral)

def recoverSecp256k1 (digest signature : ByteArray) (recoveryId : Nat) : Except Error ByteArray := do
  let some sig := decodeSignature .secp256k1 signature | throw .invalidInput
  unless recoveryId < 4 do throw .invalidInput
  unless digest.size = 32 do throw .unexpectedDigestSize
  let some ephemeral := decompress (recoveryX sig recoveryId) (recoveryId % 2)
    | throw .invalidInput
  let hash := readBigEndian digest
  let key@(.affine x y) := recoveryPoint sig hash ephemeral | throw .invalidInput
  unless verifies .secp256k1 key hash sig do throw .invalidInput
  return encodeUncompressed x y

theorem recoverSecp256k1_spec (digest signature output : ByteArray) (recoveryId : Nat) :
    recoverSecp256k1 digest signature recoveryId = .ok output ↔
      recoveryId < 4 ∧ digest.size = 32 ∧ ∃ sig ephemeral x y,
        decodeSignature .secp256k1 signature = some sig ∧
        decompress (recoveryX sig recoveryId) (recoveryId % 2) = some ephemeral ∧
        recoveryPoint sig (readBigEndian digest) ephemeral = .affine x y ∧
        verifies .secp256k1 (.affine x y) (readBigEndian digest) sig = true ∧
        output = encodeUncompressed x y := by
  cases sigRule : decodeSignature .secp256k1 signature with
  | none => simp [recoverSecp256k1, sigRule, throw]
  | some sig =>
    by_cases idRule : recoveryId < 4
    · by_cases sizeRule : digest.size = 32
      · cases ephRule : decompress (recoveryX sig recoveryId) (recoveryId % 2) with
        | none =>
          simp [recoverSecp256k1, sigRule, idRule, sizeRule, ephRule, throw]
        | some ephemeral =>
          cases pointRule : recoveryPoint sig (readBigEndian digest) ephemeral with
          | infinity =>
            simp [recoverSecp256k1, sigRule, idRule, sizeRule, ephRule, pointRule, throw]
          | affine x y =>
            by_cases valid : verifies .secp256k1 (.affine x y) (readBigEndian digest) sig = true <;>
              simp [recoverSecp256k1, sigRule, idRule, sizeRule, ephRule, pointRule, valid,
                Bind.bind, Except.bind, Pure.pure, Except.pure, throw]
            constructor
            · intro encoded
              exact ⟨x, y, ⟨rfl, rfl⟩, valid, encoded.symm⟩
            · rintro ⟨_, _, ⟨rfl, rfl⟩, _, encoded⟩
              exact encoded.symm
      · simp [recoverSecp256k1, sigRule, idRule, sizeRule, Bind.bind, Except.bind, Pure.pure,
          Except.pure, throw]
    · simp [recoverSecp256k1, sigRule, idRule, Bind.bind, Except.bind, Pure.pure, Except.pure,
        throw]

theorem recovered_key_size (digest signature output : ByteArray) (recoveryId : Nat)
    (recovered : recoverSecp256k1 digest signature recoveryId = .ok output) :
    output.size = 65 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := (recoverSecp256k1_spec _ _ _ _).mp recovered
  simp

end SorobanLean.Host.Ecdsa
