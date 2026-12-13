import SorobanLean.Host.PointAbi

namespace PointAbiTests
open SorobanLean.Host PointAbi Endian

private def invalid {α : Type} : Except HostError α → Bool
  | .error (.hostError 5 2) => true
  | _ => false

private def generator := writeBE 32 1 ++ writeBE 32 2
private def zero := writeBE 64 0
private def inf (n : Nat) := writeBE 1 0x40 ++ writeBE (n-1) 0

-- BN254 generator, cancellation and scalar reduction.
#guard (bnG1OnCurve generator).toOption == some true
#guard (bnG1OnCurve (writeBE 64 1)).toOption == some false
#guard invalid (bnG1OnCurve (writeBE 63 0))
#guard invalid (bnG1Add generator (writeBE 64 1))
#guard (bnG1Add generator zero).toOption == some generator
#guard (bnG1Add generator (writeBE 32 1 ++ writeBE 32 (CurveGroup.Group.bnG1.prime - 2))).toOption == some zero
#guard (bnG1Mul generator (BitVec.ofNat 256 (CurveGroup.Group.bnG1.order + 1))).toOption == some generator
#guard (bnG1Msm [generator, generator] [1, 2]).toOption == (bnG1Mul generator 3).toOption
#guard invalid (bnG1Msm [generator, zero] [1])
#guard invalid (bnG1Msm [] [])
#guard (bn [generator] [writeBE 128 0]).toOption == some true
#guard invalid (bn [generator] [writeBE 127 0])

-- The infinity flag is part of the encoding. Ordinary off-curve inputs
-- return false from the curve query and fail the subgroup query.
#guard (blsG1OnCurve (writeBE 96 0)).toOption == some false
#guard invalid (blsG1Check (writeBE 96 0))
#guard invalid (blsG2OnCurve (writeBE 1 0x40 ++ writeBE 191 1))
#guard invalid (blsG1OnCurve (writeBE 1 0x20 ++ writeBE 95 0))
#guard (blsG1Check (inf 96)).toOption == some true
#guard (blsG2Check (inf 192)).toOption == some true
#guard (blsG1Msm [inf 96] [3]).toOption == some (inf 96)
#guard (blsG2Msm [inf 192] [3]).toOption == some (inf 192)
#guard (bls [inf 96] [inf 192]).toOption == some true
#guard invalid (bls [] [])
#guard invalid (bls [inf 96] [])

-- Mapping to the curve allows non-subgroup points. Multiplication must
-- check subgroup membership even when the scalar is zero.
#guard (mapFpToG1 (writeBE 48 0)).toOption.any fun p =>
  (blsG1Add p (inf 96)).toOption == some p && invalid (blsG1Mul p 0)
#guard (mapFp2ToG2 (writeBE 96 0)).toOption.any fun p =>
  (blsG2Add p (inf 192)).toOption == some p && invalid (blsG2Mul p 0)
#guard invalid (mapFpToG1 (writeBE 47 0))
#guard invalid (mapFp2ToG2 (writeBE 97 0))
#guard invalid (mapFpToG1 (writeBE 48 CurveGroup.Group.blsG1.prime))
#guard invalid (mapFp2ToG2 (writeBE 48 CurveGroup.Group.blsG2.prime ++ writeBE 48 0))
#guard invalid (hashToG1 ByteArray.empty ByteArray.empty)
#guard invalid (hashToG2 ByteArray.empty (writeBE 256 0))

-- Byte vectors from soroban-env-host 30.0.1. Each expected output was
-- checked against addition, multiplication by 2 and a single-term MSM
-- with scalar 2. BLS inputs are hash_to_g{1,2}("abc", "srbl").
private def twiceG1 :=
  writeBE 48 0x02f945a0bce8a9a55229f162e6829553607032a1bf98cde66e34e22df19b50dc2eda2215b0683ebe172479ce4df8f66f ++
  writeBE 48 0x086c8472622ade48252dbf74215efe8bb41306a17b6428d75e967936f1383bfbd13b4505c89c1169e0288d39abfe1536
private def twiceG2 :=
  writeBE 48 0x000cc14f34f23a2d96fe4969f7c849deb7d8a872f72e8e06bbe2a291f5c64be90efbf2f8d1feb4cd027121007b452334 ++
  writeBE 48 0x0a1206b6a18c47abd65cc62af8e6a656dc76484c5d99a0f3f1b8495ecb85addb6e8fc05b5755a807d8774f45e33b791b ++
  writeBE 48 0x1769ec469265bdfdacd1e961cc6da5b2a31200ae62d95ed13b8c5983a0983e3427cc7bdaccae5cbcc22467c3852ae2c7 ++
  writeBE 48 0x04b97f2b875d6edd399d7dd1633fb90af8ccc20cac96e805b0213988d599011b04d3d568cfaffbecec6356654ce059c9
private def twiceBn :=
  writeBE 32 0x030644e72e131a029b85045b68181585d97816a916871ca8d3c208c16d87cfd3 ++
  writeBE 32 0x15ed738c0e0a7c92e7845f96b2ae9c0a68a6a449e3538fc7ff3ebf7a5a18a2c4

#guard (bnG1Add generator generator).toOption == some twiceBn
#guard (bnG1Mul generator 2).toOption == some twiceBn
#guard (bnG1Msm [generator] [2]).toOption == some twiceBn
#guard (hashToG1 "abc".toUTF8 "srbl".toUTF8).toOption.any fun p =>
  (blsG1OnCurve p).toOption == some true && (blsG1Check p).toOption == some true &&
  (blsG1Add p p).toOption == some twiceG1 && (blsG1Mul p 2).toOption == some twiceG1 &&
  (blsG1Msm [p] [2]).toOption == some twiceG1 && (bls [p] [inf 192]).toOption == some true
#guard (hashToG2 "abc".toUTF8 "srbl".toUTF8).toOption.any fun p =>
  (blsG2OnCurve p).toOption == some true && (blsG2Check p).toOption == some true &&
  (blsG2Add p p).toOption == some twiceG2 && (blsG2Mul p 2).toOption == some twiceG2 &&
  (blsG2Msm [p] [2]).toOption == some twiceG2

end PointAbiTests

-- Pass the binary output of tests/host/hash_to_curve.rs to compare the
-- original host's point outputs directly with the new byte-level aliases.
open SorobanLean.Host PointAbi Endian

private def comparePoint (stream : IO.FS.Stream) (size : Nat)
    (result : Except HostError ByteArray) : IO Unit := do
  let .ok actual := result | throw (IO.userError "expected point bytes")
  unless actual.size == size && (← stream.read size.toUSize) == actual do
    throw (IO.userError "point encoding differs from the host")

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected output from tests/host/hash_to_curve.rs")
  let stream := IO.FS.Stream.ofHandle (← IO.FS.Handle.mk path .read)
  let last := CurveGroup.Group.blsG1.prime - 1
  for n in [0,1,2,17,last] do
    comparePoint stream 96 (mapFpToG1 (writeBE 48 n))
  for (a,b) in [(0,0),(1,0),(0,1),(3,7),(last,last)] do
    comparePoint stream 192 (mapFp2ToG2 (writeBE 48 b ++ writeBE 48 a))
  let cases : List (ByteArray × ByteArray) :=
    [(ByteArray.empty, "srbl".toUTF8), ("abc".toUTF8, "srbl".toUTF8),
     ("abc".toUTF8, ⟨Array.replicate 255 9⟩), (⟨Array.replicate 129 255⟩, ⟨#[0]⟩)]
  for (message, domain) in cases do
    comparePoint stream 96 (hashToG1 message domain)
    comparePoint stream 192 (hashToG2 message domain)
  unless (← stream.read 1).isEmpty do throw (IO.userError "unexpected host output")
  IO.println "18 byte-level PointAbi outputs matched soroban-env-host 30.0.1"

#assert_module_standard_axioms
