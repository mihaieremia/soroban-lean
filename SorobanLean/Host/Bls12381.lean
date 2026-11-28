import SorobanLean.Host.Ecdsa

namespace SorobanLean.Host.Bls12381

def prime : Nat :=
  0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab

def order : Nat := ScalarField.Field.bls12_381.modulus

/-- Coordinates in Fp[i]/(i² + 1), with Fp embedded as the real component. -/
structure Fp2 where
  real : Nat
  imag : Nat
  deriving DecidableEq, Repr

namespace Fp2

def ofNat (n : Nat) : Fp2 := ⟨n % prime, 0⟩
instance (n : Nat) : OfNat Fp2 n where ofNat := ofNat n

private def subMod (a b : Nat) : Nat := (a % prime + prime - b % prime) % prime

instance : Add Fp2 where
  add a b := ⟨(a.real + b.real) % prime, (a.imag + b.imag) % prime⟩

instance : Sub Fp2 where
  sub a b := ⟨subMod a.real b.real, subMod a.imag b.imag⟩

instance : Neg Fp2 where
  neg a := 0 - a

instance : Mul Fp2 where
  mul a b := ⟨subMod (a.real * b.real) (a.imag * b.imag),
    (a.real * b.imag + a.imag * b.real) % prime⟩

def inv (a : Fp2) : Fp2 :=
  let factor := ScalarField.modPow prime ((a.real * a.real + a.imag * a.imag) % prime) (prime - 2)
  ⟨a.real * factor % prime, subMod 0 (a.imag * factor)⟩

instance : Div Fp2 where
  div a b := a * b.inv

def valid (a : Fp2) : Bool := a.real < prime && a.imag < prime

end Fp2

inductive Group where
  | g1 | g2
  deriving DecidableEq, Repr

def Group.coordinateSize : Group → Nat
  | .g1 => 48
  | .g2 => 96

def Group.b : Group → Fp2
  | .g1 => 4
  | .g2 => ⟨4, 4⟩

inductive Point where
  | infinity
  | affine (x y : Fp2)
  deriving DecidableEq, Repr

def Point.onCurve (group : Group) : Point → Bool
  | .infinity => true
  | .affine x y => decide (y * y = x * x * x + group.b)

def Point.add : Point → Point → Point
  | .infinity, point | point, .infinity => point
  | .affine x₁ y₁, .affine x₂ y₂ =>
    if x₁ = x₂ ∧ y₁ + y₂ = 0 then .infinity
    else
      let slope :=
        if x₁ = x₂ then (3 * x₁ * x₁) / (2 * y₁)
        else (y₂ - y₁) / (x₂ - x₁)
      let x := slope * slope - x₁ - x₂
      .affine x (slope * (x₁ - x) - y₁)

/-- Left-to-right binary multiplication uses the full integer scalar for subgroup tests. -/
def Point.mul (scalar : Nat) (point : Point) : Point :=
  if scalar = 0 then .infinity
  else
    let half := mul (scalar / 2) point
    let doubled := half.add half
    if scalar % 2 = 0 then doubled else doubled.add point
termination_by scalar
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

def Point.inSubgroup (point : Point) : Bool := decide (point.mul order = .infinity)

def decodeCoordinate (group : Group) (bytes : ByteArray) (offset : Nat) : Fp2 :=
  let first := Ecdsa.readBigEndian (bytes.extract offset (offset + 48))
  match group with
  | .g1 => ⟨first, 0⟩
  | .g2 => ⟨Ecdsa.readBigEndian (bytes.extract (offset + 48) (offset + 96)), first⟩

def encodeCoordinate (group : Group) (coordinate : Fp2) : ByteArray :=
  match group with
  | .g1 => Ecdsa.writeBigEndian 48 coordinate.real
  | .g2 => Ecdsa.writeBigEndian 48 coordinate.imag ++ Ecdsa.writeBigEndian 48 coordinate.real

def infinityEncoding (group : Group) : ByteArray :=
  ⟨#[0x40] ++ Array.replicate (2 * group.coordinateSize - 1) 0⟩

def encode (group : Group) : Point → ByteArray
  | .infinity => infinityEncoding group
  | .affine x y => encodeCoordinate group x ++ encodeCoordinate group y

/-- Protocol uncompressed encoding, before selecting an on-curve or subgroup validation mode. -/
def decode (group : Group) (bytes : ByteArray) : Option Point :=
  if bytes.size != 2 * group.coordinateSize then none
  else if bytes == infinityEncoding group then some .infinity
  else if bytes[0]!.toNat ≥ 32 then none
  else
    let x := decodeCoordinate group bytes 0
    let y := decodeCoordinate group bytes group.coordinateSize
    if x.valid && y.valid then some (.affine x y) else none

@[simp] theorem encode_size (group : Group) (point : Point) :
    (encode group point).size = 2 * group.coordinateSize := by
  cases point with
  | infinity =>
    change (#[0x40] ++ Array.replicate (2 * group.coordinateSize - 1) 0 : Array UInt8).size = _
    simp only [Array.size_append, Array.size_replicate, List.size_toArray, List.length_cons,
      List.length_nil, Nat.zero_add]
    cases group <;> rfl
  | affine x y =>
    cases group <;>
      simp only [encode, encodeCoordinate, Group.coordinateSize, ByteArray.size_append,
        Ecdsa.writeBigEndian_size] <;> rfl

@[simp] theorem decode_infinity (group : Group) :
    decode group (encode group .infinity) = some .infinity := by
  have size := encode_size group .infinity
  change (infinityEncoding group).size = _ at size
  simp [encode, decode, size]

theorem decode_finite (group : Group) (bytes : ByteArray) (x y : Fp2) :
    decode group bytes = some (.affine x y) ↔
      bytes.size = 2 * group.coordinateSize ∧ bytes ≠ infinityEncoding group ∧
      bytes[0]!.toNat < 32 ∧
      decodeCoordinate group bytes 0 = x ∧ decodeCoordinate group bytes group.coordinateSize = y ∧
      x.valid = true ∧ y.valid = true := by
  by_cases size : bytes.size = 2 * group.coordinateSize
  · by_cases infinity : bytes = infinityEncoding group
    · simp [decode, infinity]
    · by_cases flags : bytes[0]!.toNat < 32
      · by_cases validX : (decodeCoordinate group bytes 0).valid = true <;>
          by_cases validY : (decodeCoordinate group bytes group.coordinateSize).valid = true <;>
          simp_all [decode, Nat.not_le] <;> grind
      · simp [decode, size, infinity, Nat.le_of_not_gt flags, flags]
  · simp [decode, size]

theorem subgroup_spec (point : Point) :
    point.inSubgroup = true ↔ point.mul order = .infinity := by
  simp [Point.inSubgroup]

end SorobanLean.Host.Bls12381
