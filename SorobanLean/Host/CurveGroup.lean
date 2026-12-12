import SorobanLean.Host.Error
import SorobanLean.ProofAudit

/-! Affine arithmetic on decoded coordinates for the host's uncompressed
BLS12-381 and BN254 points. Coordinates are canonical residues, with
Fq2 represented as c0 + c1*i, i² = -1. Point codecs and charging are
outside these operations. No cryptographic hardness assumption is used. -/
namespace SorobanLean.Host.CurveGroup

inductive Group where
  | blsG1 | blsG2 | bnG1
  deriving DecidableEq

def Group.prime : Group → Nat
  | .bnG1 => 21888242871839275222246405745257275088696311157297823662689037894645226208583
  | _ => 4002409555221667393417789825735904156556882819939007885332058136124031650490837864442687629129015664037894272559787

def Group.order : Group → Nat
  | .bnG1 => ScalarField.Field.bn254.modulus
  | _ => ScalarField.Field.bls12_381.modulus

abbrev Coord := Nat × Nat
abbrev Point := Option (Coord × Coord)

def plus (p : Nat) (x y : Coord) : Coord :=
  ((x.1 + y.1) % p, (x.2 + y.2) % p)

def minus (p : Nat) (x y : Coord) : Coord :=
  ((x.1 + p - y.1) % p, (x.2 + p - y.2) % p)

def mul (p : Nat) (x y : Coord) : Coord :=
  ((x.1*y.1 + p - (x.2*y.2 % p)) % p, (x.1*y.2 + x.2*y.1) % p)

def inv (p : Nat) (x : Coord) : Coord :=
  let v := Ecdsa.inverse p ((x.1*x.1 + x.2*x.2) % p)
  mul p (x.1, p - x.2) (v, 0)

def onCurve (g : Group) : Point → Bool
  | none => true
  | some (x,y) =>
    let p := g.prime
    let b := match g with
      | .bnG1 => (3,0)
      | .blsG1 => (4,0)
      | .blsG2 => (4,4)
    x.1 < p && x.2 < p && y.1 < p && y.2 < p &&
      (g == .blsG2 || (x.2 == 0 && y.2 == 0)) &&
      mul p y y == plus p (mul p x (mul p x x)) b

def add (g : Group) : Point → Point → Point
  | none, q => q
  | q, none => q
  | some (x,y), some (u,v) =>
    let p := g.prime
    if x == u && plus p y v == (0,0) then none else
    let slope := if x == u then
        mul p (mul p (3,0) (mul p x x)) (inv p (plus p y y))
      else mul p (minus p v y) (inv p (minus p u x))
    let a := minus p (minus p (mul p slope slope) x) u
    some (a, minus p (mul p slope (minus p x a)) y)

def times (g : Group) (q : Point) (n : Nat) : Point :=
  if n = 0 then none else
    let half := times g q (n / 2)
    let twice := add g half half
    if n % 2 = 0 then twice else add g twice q
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

def inSubgroup (g : Group) (q : Point) : Bool :=
  onCurve g q && (g == .bnG1 || (times g q g.order).isNone)

abbrev Result := Except HostError
private def invalid : HostError := .hostError 5 2

def check (g : Group) (q : Point) : Result Bool :=
  if onCurve g q then .ok (inSubgroup g q) else .error invalid

def checkedAdd (g : Group) (q r : Point) : Result Point :=
  if onCurve g q && onCurve g r then .ok (add g q r) else .error invalid

def checkedMul (g : Group) (q : Point) (k : BitVec 256) : Result Point :=
  if inSubgroup g q then .ok (times g q (k.toNat % g.order)) else .error invalid

def msm (g : Group) (qs : List Point) (ks : List (BitVec 256)) : Result Point :=
  if qs.isEmpty || qs.length != ks.length || !qs.all (inSubgroup g) then .error invalid
  else .ok ((qs.zip ks).foldl (fun acc (q,k) => add g acc (times g q (k.toNat % g.order))) none)

theorem identity (g : Group) (q : Point) (h : onCurve g q = true) :
    checkedAdd g q none = .ok q := by
  simp [checkedAdd, h, show onCurve g none = true by rfl, show add g q none = q by cases q <;> rfl]

theorem zero (g : Group) (q : Point) (h : inSubgroup g q = true) :
    checkedMul g q 0 = .ok none := by
  simp [checkedMul, h, times]

abbrev blsG1Add := checkedAdd .blsG1
abbrev blsG2Add := checkedAdd .blsG2
abbrev bnG1Add := checkedAdd .bnG1
abbrev blsG1Mul := checkedMul .blsG1
abbrev blsG2Mul := checkedMul .blsG2
abbrev bnG1Mul := checkedMul .bnG1
abbrev blsG1Msm := msm .blsG1
abbrev blsG2Msm := msm .blsG2
abbrev bnG1Msm := msm .bnG1
abbrev blsG1Check := check .blsG1
abbrev blsG2Check := check .blsG2
abbrev blsG1OnCurve := onCurve .blsG1
abbrev blsG2OnCurve := onCurve .blsG2
abbrev bnG1OnCurve := onCurve .bnG1

end SorobanLean.Host.CurveGroup
#assert_module_standard_axioms
