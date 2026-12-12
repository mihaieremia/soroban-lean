import SorobanLean.Host.CurveGroup

/-! Decoded product-equals-one test via the reduced Tate pairing on the
order-r subgroups. This uses a full r-bit Miller loop, rather than the
optimized Ate loop in Arkworks. Vertical denominators are in Fp6 and
eliminated by the final exponent. Equality of the two identity tests
is a mathematical correspondence obligation, not a theorem in this file. -/
namespace SorobanLean.Host.Pairing
open CurveGroup

-- Coefficients in Fp2[w] / (w^6 - ξ), in ascending degree.
private abbrev Ext := Array Coord
private def one : Ext := #[(1,0),(0,0),(0,0),(0,0),(0,0),(0,0)]
private def twist (g : Group) : Coord := if g == .bnG1 then (9,1) else (1,1)

private def product (g : Group) (a b : Ext) : Ext := Id.run do
  let mut out : Ext := Array.replicate 6 (0,0)
  for i in [:6] do
    for j in [:6] do
      let k := (i+j) % 6
      let v := mul g.prime a[i]! b[j]!
      let term := if i+j < 6 then v else mul g.prime v (twist g)
      out := out.set! k (plus g.prime out[k]! term)
  return out

private def validTwist (g : Group) (q : Point) : Bool :=
  if g == .blsG1 then inSubgroup .blsG2 q else
  match q with
  | none => true
  | some (x,y) =>
    let p := g.prime
    let b := mul p (3,0) (inv p (twist g))
    x.1 < p && x.2 < p && y.1 < p && y.2 < p &&
      mul p y y == plus p (mul p x (mul p x x)) b && (times g q g.order).isNone

private def line (g : Group) (a b q : Point) : Ext :=
  match a, b, q with
  | some (x,y), some (u,v), some (qx,qy) =>
    let p := g.prime
    if x == u && plus p y v == (0,0) then one else
    let m := if x == u then mul p (mul p (3,0) (mul p x x)) (inv p (plus p y y))
             else mul p (minus p v y) (inv p (minus p u x))
    let c := minus p (mul p m x) y
    let d := minus p (0,0) (mul p m qx)
    if g == .bnG1 then #[c,(0,0),d,qy,(0,0),(0,0)]
    else
      let r := inv p (twist g)
      #[c,(0,0),(0,0),mul p qy r,mul p d r,(0,0)]
  | _, _, _ => one

private def bits (n : Nat) : List Nat := (List.range n.log2).reverse

private def miller (g : Group) (a q : Point) : Ext := Id.run do
  if a.isNone || q.isNone then return one
  let mut t := a
  let mut f := one
  for i in bits g.order do
    f := product g (product g f f) (line g t t q)
    t := add g t t
    if g.order.testBit i then
      f := product g f (line g t a q)
      t := add g t a
  return f

private def check (g : Group) (ps qs : List Point) : Except HostError Bool := do
  if ps.isEmpty || ps.length != qs.length || !ps.all (inSubgroup g) || !qs.all (validTwist g) then
    throw (.hostError 5 2)
  let f := (ps.zip qs).foldl (fun x (a,b) => product g x (miller g a b)) one
  if f == one then return true
  let n := (g.prime ^ 12 - 1) / g.order
  let out := (bits n).foldl (fun x i =>
    let sq := product g x x
    if n.testBit i then product g sq f else sq) f
  return out == one

def bls := check .blsG1
def bn := check .bnG1

private theorem product_one (g : Group) : product g one one = one := by
  cases g <;> decide +kernel

private theorem times_none (g : Group) (n : Nat) : times g none n = none := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [times]
    split
    · rfl
    · rw [ih (n / 2) (by omega)]
      simp [add]

private theorem neutral (g : Group) (p : Point) (h : inSubgroup g p = true) :
    check g [p] [none] = .ok true := by
  have v : validTwist g none = true := by simp [validTwist, inSubgroup, onCurve, times_none]
  have m : miller g p none = one := by simp [miller]
  simp [check, h, v, m, product_one]
  rfl

theorem bn_neutral (p : Point) (h : inSubgroup .bnG1 p = true) :
    bn [p] [none] = .ok true := neutral .bnG1 p h

theorem bls_neutral (p : Point) (h : inSubgroup .blsG1 p = true) :
    bls [p] [none] = .ok true := neutral .blsG1 p h

end SorobanLean.Host.Pairing
#assert_module_standard_axioms
