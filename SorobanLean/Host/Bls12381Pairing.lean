import SorobanLean.Host.Bls12381

namespace SorobanLean.Host.Bls12381

/-- Power basis for Fp2[w]/(w⁶ - (1+i)), in increasing degree. -/
private abbrev Fp12 := Vector Fp2 6

private def fp12One : Fp12 := #v[1, 0, 0, 0, 0, 0]
private def fp12Zero : Fp12 := #v[0, 0, 0, 0, 0, 0]

private def fp12Mul (a b : Fp12) : Fp12 := Id.run do
  let mut out := fp12Zero
  for i in List.finRange 6 do
    for j in List.finRange 6 do
      let degree := i.val + j.val
      let term := a[i] * b[j]
      let reduced := if degree < 6 then term else term * ⟨1, 1⟩
      let index : Fin 6 := ⟨degree % 6, Nat.mod_lt _ (by decide)⟩
      out := out.set index (out[index] + reduced)
  return out

private def fp12Pow (a : Fp12) (n : Nat) : Fp12 :=
  if n = 0 then fp12One
  else
    let half := fp12Pow a (n / 2)
    let sq := fp12Mul half half
    if n % 2 = 0 then sq else fp12Mul sq a
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

private structure Homogeneous where
  x : Fp2
  y : Fp2
  z : Fp2

private structure Line where
  constant : Fp2
  x : Fp2
  y : Fp2

/-- Line coefficients for the BLS12-381 M-type twist. Coordinates use x/z and y/z. -/
private def doubleLine (r : Homogeneous) : Homogeneous × Line :=
  let half : Fp2 := ⟨(prime + 1) / 2, 0⟩
  let a := r.x * r.y * half
  let b := r.y * r.y
  let c := r.z * r.z
  let e := Group.g2.b * (3 * c)
  let f := 3 * e
  let g := (b + f) * half
  let h := (r.y + r.z) * (r.y + r.z) - (b + c)
  let next := ⟨a * (b - f), g * g - 3 * e * e, b * h⟩
  (next, ⟨e - b, 3 * r.x * r.x, -h⟩)

private def addLine (r : Homogeneous) (qx qy : Fp2) : Homogeneous × Line :=
  let theta := r.y - qy * r.z
  let lambda := r.x - qx * r.z
  let c := theta * theta
  let d := lambda * lambda
  let e := lambda * d
  let f := r.z * c
  let g := r.x * d
  let h := e + f - 2 * g
  let next := ⟨lambda * h, theta * (g - h) - e * r.y, r.z * e⟩
  (next, ⟨theta * qx - lambda * qy, -theta, lambda⟩)

private def evalLine (line : Line) (px py : Fp2) : Fp12 :=
  #v[line.constant, 0, line.x * px, line.y * py, 0, 0]

private def miller (p q : Point) : Fp12 := Id.run do
  let .affine px py := p | return fp12One
  let .affine qx qy := q | return fp12One
  let x : Nat := 0xd201000000010000
  let mut r : Homogeneous := ⟨qx, qy, 1⟩
  let mut f := fp12One
  for offset in [0:63] do
    let (doubled, line) := doubleLine r
    r := doubled
    f := fp12Mul (fp12Mul f f) (evalLine line px py)
    if x.testBit (62 - offset) then
      let (added, line) := addLine r qx qy
      r := added
      f := fp12Mul f (evalLine line px py)
  -- The negative BLS parameter uses the conjugate in the quadratic extension Fp12/Fp6.
  return #v[f[0], -f[1], f[2], -f[3], f[4], -f[5]]

/-- The order-r target field exponent from the BLS12-381 parameters. -/
def finalExponent : Nat := (prime ^ 12 - 1) / order

/-- Expanding the pinned Arkworks final-exponentiation chain gives three times
the full exponent. The scalar order is coprime to three, so taking this extra
power preserves the identity test in the order-r target subgroup. -/
theorem pinned_final_exponent :
    let p : Int := prime
    let x : Int := -0xd201000000010000
    (p ^ 6 - 1) * (p ^ 2 + 1) *
      (3 + (p ^ 2 - 1 + x ^ 2) * (p + x) * (x - 1) ^ 2) =
      3 * (finalExponent : Int) := by
  decide

theorem order_coprime_three : Nat.Coprime 3 order := by decide

/-- Pairing product test on validated, equally sized vectors.
The final exponent maps the Miller product into the order-r target subgroup. -/
def pairingProductIsOne (g1 g2 : List Point) : Option Bool :=
  let product := (g1.zipWith miller g2).foldl fp12Mul fp12One
  if product = fp12Zero then none
  else some (decide (fp12Pow product finalExponent = fp12One))

end SorobanLean.Host.Bls12381
