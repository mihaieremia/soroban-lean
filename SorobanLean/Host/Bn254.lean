import SorobanLean.Host.ScalarField

namespace SorobanLean.Host.Bn254

def modulus : Nat :=
  21888242871839275222246405745257275088696311157297823662689037894645226208583

def addFp (x y : Nat) : Nat := (x + y) % modulus
def subFp (x y : Nat) : Nat := (x + modulus - y) % modulus
def mulFp (x y : Nat) : Nat := (x * y) % modulus
def invFp (x : Nat) : Nat := ScalarField.modPow modulus x (modulus - 2)

inductive G1 where
  | infinity
  | affine (x y : Nat)
  deriving DecidableEq, Repr

def G1.isOnCurve : G1 → Bool
  | .infinity => true
  | .affine x y => mulFp y y == addFp (mulFp (mulFp x x) x) 3

/-- G1 affine addition on canonical coordinates. Its domain includes the identity. -/
def G1.add : G1 → G1 → G1
  | .infinity, point | point, .infinity => point
  | .affine x y, .affine x' y' =>
    if x = x' && (y != y' || y == 0) then .infinity
    else
      let slope :=
        if x = x' then mulFp (mulFp 3 (mulFp x x)) (invFp (mulFp 2 y))
        else mulFp (subFp y' y) (invFp (subFp x' x))
      let rx := subFp (subFp (mulFp slope slope) x) x'
      .affine rx (subFp (mulFp slope (subFp x rx)) y)

def G1.mul (point : G1) (scalar : Nat) : G1 :=
  if scalar = 0 then .infinity
  else
    let half := point.mul (scalar / 2)
    let doubled := half.add half
    if scalar % 2 = 0 then doubled else doubled.add point
termination_by scalar
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

def G1.mulScalar (point : G1) (scalar : Math.Word) : G1 :=
  point.mul (ScalarField.residue .bn254 scalar)

/-- Each finite coordinate is a canonical 32-byte big-endian Fp element.
Both zero coordinates encode the identity. The top two flag bits are
automatically rejected by the Fp range check. -/
def decodeG1 (bytes : ByteArray) : Option G1 := do
  guard (bytes.size = 64)
  let x := Int256Codec.bigEndianNat (bytes.extract 0 32)
  let y := Int256Codec.bigEndianNat (bytes.extract 32 64)
  guard (x < modulus && y < modulus)
  return if x = 0 && y = 0 then .infinity else .affine x y

def decodeCheckedG1 (bytes : ByteArray) : Option G1 := do
  let point ← decodeG1 bytes
  guard point.isOnCurve
  return point

def encodeG1 (point : G1) : ByteArray :=
  let (x, y) := match point with
    | .infinity => (0, 0)
    | .affine x y => (x, y)
  Int256Codec.u256_val_to_be_bytes (BitVec.ofNat 256 x) ++ Int256Codec.u256_val_to_be_bytes (BitVec.ofNat 256 y)

/-- Nonempty vectors are checked after decoding, matching the native MSM input order. -/
def msm (points : List G1) (scalars : List Math.Word) : Option G1 :=
  if points.isEmpty || points.length != scalars.length then none
  else some ((points.zipWith G1.mulScalar scalars).foldl G1.add .infinity)

@[simp] theorem add_infinity_left (point : G1) : G1.infinity.add point = point := by
  cases point <;> rfl

@[simp] theorem add_infinity_right (point : G1) : point.add .infinity = point := by
  cases point <;> rfl

@[simp] theorem mul_zero (point : G1) : point.mul 0 = .infinity := by
  rw [G1.mul]
  rfl

@[simp] theorem mul_one (point : G1) : point.mul 1 = point := by
  rw [G1.mul]
  simp

theorem mulScalar_residue_eq (point : G1) (x y : Math.Word)
    (same : ScalarField.residue .bn254 x = ScalarField.residue .bn254 y) :
    point.mulScalar x = point.mulScalar y := by
  simp [G1.mulScalar, same]

@[simp] theorem encodeG1_size (point : G1) : (encodeG1 point).size = 64 := by
  have size (word : Math.Word) := (Int256Codec.u256_val_to_be_bytes_spec word).1
  cases point <;> simp [encodeG1, size]

theorem decodeCheckedG1_spec (bytes : ByteArray) (point : G1) :
    decodeCheckedG1 bytes = some point ↔ decodeG1 bytes = some point ∧ point.isOnCurve = true := by
  cases decoded : decodeG1 bytes with
  | none => simp [decodeCheckedG1, decoded]
  | some decodedPoint =>
    cases valid : decodedPoint.isOnCurve
    · simp [decodeCheckedG1, decoded, valid, guard, failure, Alternative.failure,
        Bind.bind, Option.bind]
      intro same
      simpa [← same] using valid
    · simp [decodeCheckedG1, decoded, valid, guard, Pure.pure, Bind.bind, Option.bind]
      intro same
      simpa [← same] using valid

theorem decodeG1_spec (bytes : ByteArray) (point : G1) :
    decodeG1 bytes = some point ↔
      bytes.size = 64 ∧
      let x := Int256Codec.bigEndianNat (bytes.extract 0 32)
      let y := Int256Codec.bigEndianNat (bytes.extract 32 64)
      x < modulus ∧ y < modulus ∧
        (if x = 0 ∧ y = 0 then G1.infinity else .affine x y) = point := by
  by_cases size : bytes.size = 64
  · by_cases valid : Int256Codec.bigEndianNat (bytes.extract 0 32) < modulus ∧
        Int256Codec.bigEndianNat (bytes.extract 32 64) < modulus
    · simp [decodeG1, size, guard, valid, Bind.bind, Option.bind, Pure.pure]
    · simp [decodeG1, size, guard, valid, failure, Alternative.failure, Bind.bind,
        Option.bind, ← and_assoc]
  · simp [decodeG1, size, guard, failure, Alternative.failure, Bind.bind, Option.bind]

theorem msm_spec (points : List G1) (scalars : List Math.Word) (output : G1) :
    msm points scalars = some output ↔
      points ≠ [] ∧ points.length = scalars.length ∧
      (points.zipWith G1.mulScalar scalars).foldl G1.add .infinity = output := by
  cases points <;> simp [msm]

end SorobanLean.Host.Bn254
