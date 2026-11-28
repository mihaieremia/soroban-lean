import SorobanLean.Host.Bn254

namespace SorobanLean.Host.Bn254

/-- Quadratic extension Fp[i] with i² = -1. -/
structure Fp2 where
  real : Nat
  imag : Nat
  deriving DecidableEq, Repr

private instance : Zero Fp2 := ⟨⟨0, 0⟩⟩
private instance : OfNat Fp2 1 := ⟨⟨1, 0⟩⟩
private instance : Add Fp2 := ⟨fun x y => ⟨addFp x.real y.real, addFp x.imag y.imag⟩⟩
private instance : Sub Fp2 := ⟨fun x y => ⟨subFp x.real y.real, subFp x.imag y.imag⟩⟩
private instance : Neg Fp2 := ⟨fun x => 0 - x⟩
private instance : Mul Fp2 := ⟨fun x y =>
  ⟨subFp (mulFp x.real y.real) (mulFp x.imag y.imag),
   addFp (mulFp x.real y.imag) (mulFp x.imag y.real)⟩⟩

private def Fp2.scale (x : Fp2) (scalar : Nat) : Fp2 :=
  ⟨mulFp x.real scalar, mulFp x.imag scalar⟩

private def Fp2.sq (x : Fp2) : Fp2 := x * x
private def Fp2.conj (x : Fp2) : Fp2 := ⟨x.real, subFp 0 x.imag⟩

private def Fp2.inv (x : Fp2) : Fp2 :=
  x.conj.scale (invFp (addFp (mulFp x.real x.real) (mulFp x.imag x.imag)))

private def twistB : Fp2 :=
  ⟨19485874751759354771024239261021720505790618469301721065564631296452457478373,
    266929791119991161246907387137283842545076965332900288569378510910307636690⟩

inductive G2 where
  | infinity
  | affine (x y : Fp2)
  deriving DecidableEq, Repr

def G2.isOnCurve : G2 → Bool
  | .infinity => true
  | .affine x y => y.sq == x.sq * x + twistB

private def G2.add : G2 → G2 → G2
  | .infinity, point | point, .infinity => point
  | .affine x y, .affine x' y' =>
    if x = x' && (y != y' || y == 0) then .infinity
    else
      let slope :=
        if x = x' then (x.sq.scale 3) * (y.scale 2).inv
        else (y' - y) * (x' - x).inv
      let rx := slope.sq - x - x'
      .affine rx (slope * (x - rx) - y)

private def G2.mul (point : G2) (scalar : Nat) : G2 :=
  if scalar = 0 then .infinity
  else
    let half := point.mul (scalar / 2)
    let doubled := half.add half
    if scalar % 2 = 0 then doubled else doubled.add point
termination_by scalar
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

private def readFp2 (bytes : ByteArray) (offset : Nat) : Option Fp2 := do
  let imag := Int256Codec.bigEndianNat (bytes.extract offset (offset + 32))
  let real := Int256Codec.bigEndianNat (bytes.extract (offset + 32) (offset + 64))
  guard (imag < modulus && real < modulus)
  return ⟨real, imag⟩

private def frobeniusX : Fp2 :=
  ⟨21575463638280843010398324269430826099269044274347216827212613867836435027261,
    10307601595873709700152284273816112264069230130616436755625194854815875713954⟩

private def frobeniusY : Fp2 :=
  ⟨2821565182194536844548159561693502659359617185244120367078079554186484126554,
    3505843767911556378687030309984248845540243509899259641013678093033130930403⟩

private def frobeniusPoint (x y : Fp2) : Fp2 × Fp2 :=
  (x.conj * frobeniusX, y.conj * frobeniusY)

private def bnParameter : Nat := 4965661367192848881

/-- The pinned subgroup test compares the twist Frobenius with [6X²]. -/
def G2.isInSubgroup : G2 → Bool
  | .infinity => true
  | point@(.affine x y) =>
    let (fx, fy) := frobeniusPoint x y
    point.mul (6 * bnParameter ^ 2) == .affine fx fy

def decodeCheckedG2 (bytes : ByteArray) : Option G2 := do
  guard (bytes.size = 128)
  let x ← readFp2 bytes 0
  let y ← readFp2 bytes 64
  let point := if x = 0 && y = 0 then G2.infinity else G2.affine x y
  guard (point.isOnCurve && point.isInSubgroup)
  return point

/-- Fp6 = Fp2[v]/(v³ - (9 + i)). -/
private structure Fp6 where
  c0 : Fp2
  c1 : Fp2
  c2 : Fp2
  deriving DecidableEq

private def Fp2.mulNonresidue (x : Fp2) : Fp2 :=
  ⟨subFp (mulFp x.real 9) x.imag, addFp x.real (mulFp x.imag 9)⟩

private instance : Zero Fp6 := ⟨⟨0, 0, 0⟩⟩
private instance : OfNat Fp6 1 := ⟨⟨1, 0, 0⟩⟩
private instance : Add Fp6 := ⟨fun x y => ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩⟩
private instance : Mul Fp6 := ⟨fun x y =>
  ⟨x.c0 * y.c0 + (x.c1 * y.c2 + x.c2 * y.c1).mulNonresidue,
   x.c0 * y.c1 + x.c1 * y.c0 + (x.c2 * y.c2).mulNonresidue,
   x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0⟩⟩

private def Fp6.mulV (x : Fp6) : Fp6 := ⟨x.c2.mulNonresidue, x.c0, x.c1⟩

/-- Fp12 = Fp6[w]/(w² - v). -/
private structure Fp12 where
  c0 : Fp6
  c1 : Fp6
  deriving DecidableEq

private instance : Zero Fp12 := ⟨⟨0, 0⟩⟩
private instance : OfNat Fp12 1 := ⟨⟨1, 0⟩⟩
private instance : Mul Fp12 := ⟨fun x y =>
  ⟨x.c0 * y.c0 + (x.c1 * y.c1).mulV, x.c0 * y.c1 + x.c1 * y.c0⟩⟩

private def Fp12.pow (value : Fp12) (exponent : Nat) : Fp12 :=
  if exponent = 0 then 1
  else
    let half := value.pow (exponent / 2)
    let square := half * half
    if exponent % 2 = 0 then square else square * value
termination_by exponent
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

private structure Homogeneous where
  x : Fp2
  y : Fp2
  z : Fp2

private structure Line where
  c0 : Fp2
  c1 : Fp2
  c2 : Fp2

/-- Doubling with line coefficients in the D-twist convention of the host. -/
private def Homogeneous.doubleLine (r : Homogeneous) : Homogeneous × Line :=
  let half := (modulus + 1) / 2
  let a := (r.x * r.y).scale half
  let b := r.y.sq
  let c := r.z.sq
  let e := twistB * c.scale 3
  let f := e.scale 3
  let g := (b + f).scale half
  let h := (r.y + r.z).sq - (b + c)
  let i := e - b
  let j := r.x.sq
  (⟨a * (b - f), g.sq - e.sq.scale 3, b * h⟩, ⟨-h, j.scale 3, i⟩)

/-- Mixed addition with line coefficients in the D-twist convention. -/
private def Homogeneous.addLine (r : Homogeneous) (qx qy : Fp2) : Homogeneous × Line :=
  let theta := r.y - qy * r.z
  let lambda := r.x - qx * r.z
  let c := theta.sq
  let d := lambda.sq
  let e := lambda * d
  let f := r.z * c
  let g := r.x * d
  let h := e + f - g.scale 2
  let j := theta * qx - lambda * qy
  (⟨lambda * h, theta * (g - h) - e * r.y, r.z * e⟩, ⟨lambda, -theta, j⟩)

private def Line.eval (line : Line) (x y : Nat) : Fp12 :=
  ⟨⟨line.c0.scale y, 0, 0⟩, ⟨line.c1.scale x, line.c2, 0⟩⟩

/-- Signed digits of 6X + 2, least significant first, from Arkworks' BN254 config. -/
private def ateLoop : List Int :=
  [0, 0, 0, 1, 0, 1, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 1, 0, -1, 0, 0, 0,
   0, -1, 0, 0, 1, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0, 1, 0, -1, 0, 0, 0, -1, 0,
   -1, 0, 0, 0, 1, 0, 1, 1]

private def miller : G1 → G2 → Fp12
  | .infinity, _ | _, .infinity => 1
  | .affine px py, .affine qx qy =>
    let (r, f) := ateLoop.reverse.drop 1 |>.foldl (init := ((⟨qx, qy, 1⟩, 1) : Homogeneous × Fp12)) fun (r, f) bit =>
      let (r, tangent) := r.doubleLine
      let f := f * f * tangent.eval px py
      if bit = 0 then (r, f)
      else
        let (r, line) := r.addLine qx (if bit = 1 then qy else -qy)
        (r, f * line.eval px py)
    let (qx₁, qy₁) := frobeniusPoint qx qy
    let (qx₂, qy₂) := frobeniusPoint qx₁ qy₁
    let (r, line₁) := r.addLine qx₁ qy₁
    let (_, line₂) := r.addLine qx₂ (-qy₂)
    f * line₁.eval px py * line₂.eval px py

/-- The host's final exponent includes a nonzero power in Fr. For the identity
test, raising to the reduced-pairing exponent gives the same criterion. -/
private def finalExponent : Nat :=
  (modulus ^ 12 - 1) / ScalarField.Field.modulus .bn254

private theorem ark_final_exponent_factor :
    let x := bnParameter
    let k := 2 * x * (6 * x ^ 2 + 3 * x + 1)
    let hard := modulus ^ 3 * (12 * x ^ 3 + 6 * x ^ 2 + 4 * x - 1) +
      modulus ^ 2 * (12 * x ^ 3 + 6 * x ^ 2 + 6 * x) +
      modulus * (12 * x ^ 3 + 6 * x ^ 2 + 4 * x) +
      (12 * x ^ 3 + 12 * x ^ 2 + 6 * x + 1)
    (modulus ^ 6 - 1) * (modulus ^ 2 + 1) * hard = finalExponent * k ∧
      Nat.Coprime k (ScalarField.Field.modulus .bn254) := by
  decide

def pairingCheck (left : List G1) (right : List G2) : Option Bool :=
  if left.isEmpty || left.length != right.length then none
  else
    let millerProduct := (left.zipWith miller right).foldl (· * ·) 1
    if millerProduct = 0 then none
    else some (millerProduct.pow finalExponent == 1)

@[simp] theorem pairingCheck_empty (right : List G2) : pairingCheck [] right = none := by
  simp [pairingCheck]

theorem pairingCheck_length_mismatch (left : List G1) (right : List G2)
    (mismatch : left.length ≠ right.length) : pairingCheck left right = none := by
  simp [pairingCheck, mismatch]

end SorobanLean.Host.Bn254
