import tests.host.CurveGroup

/-! Emit synthetic decoded pairing checks in the host's uncompressed wire format.
Both curves use the same c1 || c0 convention for Fp2 coordinates. -/
open SorobanLean.Host CurveGroup GroupTests

private def encode (width : Nat) (g2 : Bool) : Point → ByteArray
  | none =>
    let size := width * (if g2 then 4 else 2)
    let zeros : ByteArray := ⟨Array.replicate size 0⟩
    if width == 48 then zeros.set! 0 0x40 else zeros
  | some (x,y) =>
    let parts := if g2 then [x.2,x.1,y.2,y.1] else [x.1,y.1]
    parts.foldl (fun acc n => acc ++ Endian.writeBE width n) ByteArray.empty

private def vectors (out : IO.FS.Handle) (g : Group) (p q : Point) : IO Unit := do
  let width := if g == .bnG1 then 32 else 48
  let check := if g == .bnG1 then Pairing.bn else Pairing.bls
  let emit := fun (ps qs : List Point) (expected : UInt8) => do
    let actual ← match check ps qs with
      | .ok true => pure 1
      | .ok false => pure 0
      | .error (.hostError 5 2) => pure 2
      | .error e => throw (IO.userError s!"unexpected error {repr e}")
    unless actual == expected do
      throw (IO.userError s!"width {width}, expected {expected}, got {actual}")
    out.write ⟨#[width.toUInt8, ps.length.toUInt8, qs.length.toUInt8, actual]⟩
    for a in ps do out.write (encode width false a)
    for b in qs do out.write (encode width true b)
  let a := times g p
  let b := times g q
  let neg := fun (r : Point) => r.map fun (x,y) => (x, minus g.prime (0,0) y)
  -- 2*3 + 5*7 - 41 = 0. Changing just the last term breaks the identity.
  emit [a 2,a 5,p] [b 3,b 7,neg (b 41)] 1
  emit [a 2,a 5,p] [b 3,b 7,neg (b 40)] 0
  emit [none,p] [q,none] 1
  emit [none,p] [q,q] 0
  emit [] [] 2
  emit [p] [] 2
  -- A neutral first argument cannot suppress validation of the second.
  emit [none] [some ((1,0),(1,0))] 2
  if g == .blsG1 then
    -- (0,2) is on y² = x³ + 4 but has order three.
    emit [some ((0,0),(2,0))] [none] 2

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "run tests/host/pairing.sh")
  IO.FS.withFile path .write fun out => do
    vectors out .bnG1 bn1 bn2
    vectors out .blsG1 bls1 bls2

#assert_module_standard_axioms
