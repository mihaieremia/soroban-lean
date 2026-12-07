import SorobanLean.Host.Endian
import SorobanLean.Host.ScalarField
import SorobanLean.Host.Sha512

namespace SorobanLean.Host.Ed25519

def modulus : Nat := 2^255 - 19
def scalarOrder : Nat := 2^252 + 27742317777372353535851937790883648493

private def curveD : Nat :=
  37095705934669439343138083508754565189542113879843219016388785533085940283555

private def sqrtMinusOne : Nat :=
  19681161376707505956807079304988542015446066515923890162744021073123829784752

private def addMod (a b : Nat) : Nat := (a + b) % modulus
private def subMod (a b : Nat) : Nat := (a + modulus - b) % modulus
private def mulMod (a b : Nat) : Nat := (a * b) % modulus
private def negMod (a : Nat) : Nat := (modulus - a) % modulus

/-- Extended Edwards coordinates. Decoding and the group operations use reduced coordinates. -/
structure Point where
  x : Nat
  y : Nat
  z : Nat
  t : Nat
  deriving DecidableEq, Repr

private def affine (x y : Nat) : Point := ⟨x, y, 1, mulMod x y⟩

def identity : Point := affine 0 1

def basePoint : Point :=
  affine 15112221349535400772501151409588531511454012693041857206046113283949847762202
    46316835694926478169428394003475163141307993866256225615783033603165251855960

/-- Complete addition law for the a = -1 Edwards curve in extended coordinates. -/
def Point.add (p q : Point) : Point :=
  let a := mulMod (subMod p.y p.x) (subMod q.y q.x)
  let b := mulMod (addMod p.y p.x) (addMod q.y q.x)
  let c := mulMod (2 * curveD) (mulMod p.t q.t)
  let d := mulMod 2 (mulMod p.z q.z)
  let e := subMod b a
  let f := subMod d c
  let g := addMod d c
  let h := addMod b a
  ⟨mulMod e f, mulMod g h, mulMod f g, mulMod e h⟩

def Point.neg (p : Point) : Point := { p with x := negMod p.x, t := negMod p.t }

def Point.mul (point : Point) (scalar : Nat) : Point :=
  if scalar = 0 then identity
  else
    let half := point.mul (scalar / 2)
    let double := half.add half
    if scalar % 2 = 0 then double else double.add point
termination_by scalar
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

def Point.smallOrder (point : Point) : Bool :=
  let cofactorMultiple := point.mul 8
  cofactorMultiple.x == 0 && cofactorMultiple.y == cofactorMultiple.z

abbrev littleEndian := Endian.readLE

/-- Return a square root of the ratio u/v when the Edwards decompression check succeeds. -/
def sqrtRatio (u v : Nat) : Option Nat :=
  let v3 := mulMod v (mulMod v v)
  let v7 := mulMod v (mulMod v3 v3)
  let root := mulMod (mulMod u v3) (ScalarField.modPow modulus (mulMod u v7) ((modulus - 5) / 8))
  if mulMod v (mulMod root root) = u then some root else
  let other := mulMod root sqrtMinusOne
  if mulMod v (mulMod other other) = u then some other else none

theorem sqrtRatio_equation (u v x : Nat) (root : sqrtRatio u v = some x) :
    v * (x * x) % modulus = u := by
  have equation (a : Nat) : mulMod v (mulMod a a) = v * (a * a) % modulus := by
    simp [mulMod, Nat.mul_mod_mod]
  unfold sqrtRatio at root; dsimp only at root
  split at root
  · rename_i h; cases root; rw [equation] at h; exact h
  · split at root
    · rename_i h; cases root; rw [equation] at h; exact h
    · cases root

/-- Decode the pinned dalek point representation (`CompressedEdwardsY::decompress`).
    The sign is taken from the high bit and the remaining 255 bits are reduced in
    the base field. Follows ZIP-215 decompression rules (matching `curve25519-dalek`
    4.1.3 / `ed25519-dalek` 2.2.0), so `x = 0, y = 1` with `sign = 1` decodes to
    `identity` (`smallOrder = true`) and is rejected by `verifyStrict`. -/
def decodePoint (bytes : ByteArray) : Option Point := do
  if bytes.size ≠ 32 then none else
    let packed := littleEndian bytes
    let y := (packed % 2^255) % modulus
    let yy := mulMod y y
    let root ← sqrtRatio (subMod yy 1) (addMod (mulMod curveD yy) 1)
    let sign := packed / 2^255 % 2
    let x := if root % 2 = sign then root else negMod root
    return affine x y

private theorem decodePoint_of_y_one (bytes : ByteArray) (hsize : bytes.size = 32)
    (hy : (littleEndian bytes % 2^255) % modulus = 1) :
    decodePoint bytes = some identity := by
  have hmul1 : mulMod 1 1 = 1 := by decide
  have hsub : subMod 1 1 = 0 := by decide
  have hneg0 : negMod 0 = 0 := by decide
  have hsqrt : sqrtRatio 0 (addMod (mulMod curveD 1) 1) = some 0 := by simp [sqrtRatio, mulMod]
  have hsignCases : littleEndian bytes / 2^255 % 2 = 0 ∨ littleEndian bytes / 2^255 % 2 = 1 := by
    omega
  rcases hsignCases with hsign | hsign
  · simp [decodePoint, hsize, hy, hmul1, hsub, hsqrt, hsign, identity]
  · simp [decodePoint, hsize, hy, hmul1, hsub, hsqrt, hsign, hneg0, identity]

theorem decodePoint_accepts_neg_zero_one :
    decodePoint (Endian.writeLE 32 (1 + 2^255)) = some identity := by
  have hle : littleEndian (Endian.writeLE 32 (1 + 2^255)) = 1 + 2^255 := Endian.readLE_writeLE 32 _
  exact decodePoint_of_y_one _ (Endian.writeLE_size 32 _) (by rw [hle]; decide)

theorem decodePoint_accepts_pos_zero_one : decodePoint (Endian.writeLE 32 1) = some identity := by
  have hle : littleEndian (Endian.writeLE 32 1) = 1 := Endian.readLE_writeLE 32 1
  exact decodePoint_of_y_one _ (Endian.writeLE_size 32 1) (by rw [hle]; decide)

theorem identity_smallOrder : identity.smallOrder = true := by
  have step (k : Nat) (hk : k ≠ 0) :
      identity.mul k =
        let half := identity.mul (k / 2)
        let double := half.add half
        if k % 2 = 0 then double else double.add identity := by
    rw [Point.mul]; simp [hk]
  have h0 : identity.mul 0 = identity := by simp [Point.mul]
  have h1 := step 1 (by decide)
  have h2 := step 2 (by decide)
  have h4 := step 4 (by decide)
  have h8 := step 8 (by decide)
  simp only [Point.smallOrder, h8, h4, h2, h1, h0]
  decide

def Point.compress (p : Point) : ByteArray :=
  let inverse := ScalarField.modPow modulus p.z (modulus - 2)
  let x := mulMod p.x inverse
  let y := mulMod p.y inverse
  Endian.writeLE 32 (y + x % 2 * 2^255)

structure Key where
  bytes : ByteArray
  point : Point

def decodeKey (bytes : ByteArray) : Option Key := (decodePoint bytes).map (fun point => ⟨bytes, point⟩)
def signaturePoint (signature : ByteArray) : ByteArray := signature.extract 0 32
def signatureScalar (signature : ByteArray) : Nat := littleEndian (signature.extract 32 64)
def challenge (r publicKey message : ByteArray) : Nat :=
  littleEndian (Sha512.digest (r ++ publicKey ++ message)) % scalarOrder

def recompute (key : Key) (r message : ByteArray) (s : Nat) : ByteArray :=
  let challenge := challenge r key.bytes message
  ((basePoint.mul s).add (key.point.neg.mul challenge)).compress

/-- Match the pinned strict verifier's scalar, small-order, and exact R encoding checks. -/
def verifyStrict (key : Key) (message signature : ByteArray) : Bool :=
  let r := signaturePoint signature
  let s := signatureScalar signature
  if signature.size ≠ 64 || s ≥ scalarOrder then false
  else match decodePoint r with
  | none => false
  | some point =>
    !point.smallOrder && !key.point.smallOrder && (recompute key r message s).data == r.data

theorem verifyStrict_rejects_neg_zero_key (key : Key) (message signature : ByteArray)
    (hKey : decodeKey (Endian.writeLE 32 (1 + 2^255)) = some key) :
    verifyStrict key message signature = false := by
  simp only [decodeKey, decodePoint_accepts_neg_zero_one, Option.map_some, Option.some.injEq] at hKey
  have hPt : key.point = identity := by rw [← hKey]
  by_cases size : signature.size = 64
  · by_cases scalar : signatureScalar signature < scalarOrder
    · cases point : decodePoint (signaturePoint signature) <;>
        simp [verifyStrict, size, Nat.not_le_of_gt scalar, point, hPt, identity_smallOrder]
    · simp [verifyStrict, size, Nat.le_of_not_gt scalar]
  · simp [verifyStrict, size]

theorem challenge_lt (r key message : ByteArray) : challenge r key message < scalarOrder :=
  Nat.mod_lt _ (by decide)

theorem verifyStrict_spec (key : Key) (message signature : ByteArray) :
    verifyStrict key message signature = true ↔
      signature.size = 64 ∧ signatureScalar signature < scalarOrder ∧
      ∃ point, decodePoint (signaturePoint signature) = some point ∧
        point.smallOrder = false ∧ key.point.smallOrder = false ∧
        (recompute key (signaturePoint signature) message (signatureScalar signature)).data =
          (signaturePoint signature).data := by
  by_cases size : signature.size = 64
  · by_cases scalar : signatureScalar signature < scalarOrder
    · cases point : decodePoint (signaturePoint signature) <;>
        simp [verifyStrict, size, scalar, Nat.not_le_of_gt scalar, point, and_assoc]
    · simp [verifyStrict, size, scalar, Nat.le_of_not_gt scalar]
  · simp [verifyStrict, size]

end SorobanLean.Host.Ed25519
