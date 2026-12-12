import SorobanLean.Host.HashToCurve

open SorobanLean.Host CurveGroup HashToCurve

private def rejects (result : Result Point) : Bool :=
  match result with
  | .error (.hostError 5 2) => true
  | _ => false

#guard rejects (mapFpToG1 Group.blsG1.prime)
#guard rejects (mapFp2ToG2 (0,Group.blsG2.prime))
#guard rejects (mapFp2ToG2 (Group.blsG2.prime,0))
#guard rejects (hashToG1 ByteArray.empty ByteArray.empty)
#guard rejects (hashToG2 "abc".toUTF8 ⟨Array.replicate 256 9⟩)

-- Standalone maps are on the curve but need not land in its prime-order subgroup.
#guard (mapFpToG1 0).toOption.any fun q => onCurve .blsG1 q && !inSubgroup .blsG1 q
#guard (mapFp2ToG2 (0,0)).toOption.any fun q => onCurve .blsG2 q && !inSubgroup .blsG2 q
#guard (hashToG1 "abc".toUTF8 "srbl".toUTF8).toOption.any (inSubgroup .blsG1)
#guard (hashToG2 "abc".toUTF8 "srbl".toUTF8).toOption.any (inSubgroup .blsG2)

-- Compare finite affine coordinates with the host's uncompressed c1 || c0 encoding.
private def check (stream : IO.FS.Stream) (g : Group) (result : Result Point) : IO Unit := do
  let .ok (some (x,y)) := result | throw (IO.userError "expected finite point")
  let components := if g == .blsG1 then [x.1,y.1] else [x.2,x.1,y.2,y.1]
  let bytes := components.foldl (fun acc n => acc ++ Endian.writeBE 48 n) ByteArray.empty
  unless (← stream.read bytes.size.toUSize) == bytes do
    throw (IO.userError s!"host differs at {components}")

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "run tests/host/hash_to_curve.sh")
  let stream := IO.FS.Stream.ofHandle (← IO.FS.Handle.mk path .read)
  let last := Group.blsG1.prime - 1
  for n in [0,1,2,17,last] do check stream .blsG1 (mapFpToG1 n)
  for u in [(0,0),(1,0),(0,1),(3,7),(last,last)] do check stream .blsG2 (mapFp2ToG2 u)
  let cases : List (ByteArray × ByteArray) :=
    [(ByteArray.empty, "srbl".toUTF8), ("abc".toUTF8, "srbl".toUTF8),
     ("abc".toUTF8, ⟨Array.replicate 255 9⟩), (⟨Array.replicate 129 255⟩, ⟨#[0]⟩)]
  for (msg,dst) in cases do
    check stream .blsG1 (hashToG1 msg dst)
    check stream .blsG2 (hashToG2 msg dst)
  unless (← stream.read 1).isEmpty do throw (IO.userError "unexpected host output")
  IO.println "18 BLS12-381 points and 5 error cases matched soroban-env-host 30.0.1"

#assert_module_standard_axioms
