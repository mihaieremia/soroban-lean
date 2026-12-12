import SorobanLean.Host.ScalarField
import SorobanLean.ProofAudit

/-! Decoded permutations for admitted field elements. Invalid shapes
are outside this relation. The only supported S-box degree is five. -/
namespace SorobanLean.Host.Poseidon

abbrev Row := Array Nat
abbrev Matrix := Array Row

private def dot (p : Nat) (a b : Row) : Nat :=
  ((a.zipWith (· * ·) b).foldl (· + ·) 0) % p

private def dense (p : Nat) (mat : Matrix) (v : Row) : Row :=
  mat.map (dot p v)

private def internal (p : Nat) (diag v : Row) : Row :=
  let d := match v.size with
    | 2 => #[1,2]
    | 3 => #[1,1,2]
    | _ => diag
  let sum := v.foldl (· + ·) 0
  v.zipWith (fun x c => (c*x + sum) % p) d

private def external (p : Nat) (v : Row) : Row :=
  if v.size ≤ 3 then
    let sum := v.foldl (· + ·) 0
    v.map fun x => (x + sum) % p
  else
    let mat : Matrix := #[#[5,7,1,3], #[4,6,1,1], #[1,3,5,7], #[1,1,4,6]]
    let mixed := (Array.range (v.size / 4)).flatMap fun i =>
      dense p mat (v.extract (4*i) (4*i+4))
    if v.size = 4 then mixed else
      let sums := (Array.range 4).map fun i =>
        (Array.range (v.size / 4)).foldl (fun s j => s + mixed[4*j+i]!) 0
      mixed.mapIdx fun i x => (x + sums[i % 4]!) % p

private def run (field : ScalarField.Field) (input : Row) (t d full part : Nat)
    (constants : Matrix) (params : Sum Matrix Row) : Option Row := do
  let p := field.modulus
  guard (t > 0 && input.size == t && d == 5 && full % 2 == 0 && constants.size == full + part)
  let mut state := input.map (· % p)
  match params with
  | .inl mat => guard (mat.size == t && mat.all (fun r => r.size == t))
  | .inr diag =>
    guard (diag.size == t && #[2,3,4,8,12,16,20,24].contains t)
    state := external p state
  for i in [:constants.size] do
    let rc := constants[i]!
    let inner := full / 2 ≤ i && i < full / 2 + part
    let firstOnly := inner && params.isRight
    guard (if firstOnly then rc.size > 0 else rc.size == t)
    let added := state.mapIdx fun j x => if firstOnly && j != 0 then x else (x + rc[j]!) % p
    let next := added.mapIdx fun j x => if inner && j != 0 then x else x ^ 5 % p
    state := match params with
      | .inl mat => dense p mat next
      | .inr diag => if inner then internal p diag next else external p next
  return state

def permutation (field : ScalarField.Field) (input : Row) (t d full part : Nat)
    (mds constants : Matrix) := run field input t d full part constants (.inl mds)

def permutation2 (field : ScalarField.Field) (input : Row) (t d full part : Nat)
    (diag : Row) (constants : Matrix) := run field input t d full part constants (.inr diag)

end SorobanLean.Host.Poseidon
#assert_module_standard_axioms
