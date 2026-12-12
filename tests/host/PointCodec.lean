import SorobanLean.Host.PointCodec

namespace PointCodecTests
open SorobanLean.Host CurveGroup PointCodec Endian

#guard width .bnG1 == 64 && width .blsG1 == 96 && width .blsG2 == 192

-- BN254 generator and infinity. A finite all-zero pair cannot be encoded.
def gen : Point := some ((1,0),(2,0))
def genWire := writeBE 32 1 ++ writeBE 32 2
#guard (encode .bnG1 gen).toOption == some genWire
#guard (decode .bnG1 genWire).toOption == some gen
#guard (decode .bnG1 (writeBE 64 0)).toOption == some none
#guard (encode .bnG1 (some ((0,0),(0,0)))).toOption.isNone
#guard (encode .bnG1 (some ((1,1),(2,0)))).toOption.isNone
#guard (decodeBnG2 (writeBE 128 0)).toOption == some none

-- BLS12-381 encodes infinity by 0x40 with all remaining bytes zero.
def flagged (head len : Nat) := writeBE 1 head ++ writeBE (len - 1) 0
#guard (decode .blsG1 (flagged 0x40 96)).toOption == some none
#guard (encode .blsG2 none).toOption == some (flagged 0x40 192)
#guard (decode .blsG1 (flagged 0x40 95)).toOption.isNone
#guard (decode .blsG1 (flagged 0x80 96)).toOption.isNone
#guard (decode .blsG1 (flagged 0x20 96)).toOption.isNone
#guard (decode .blsG1 (writeBE 1 0x40 ++ writeBE 95 1)).toOption.isNone

-- The two quadratic coordinates are both in c1, c0 order.
-- These synthetic coordinates check field serialization independently of the curve equation.
def fp2 : Point := some ((1,2),(3,4))
def fp2Wire (w : Nat) := writeBE w 2 ++ writeBE w 1 ++ writeBE w 4 ++ writeBE w 3
#guard (decodeBnG2 (fp2Wire 32)).toOption == some fp2
#guard (encodeBnG2 fp2).toOption == some (fp2Wire 32)
#guard (decode .blsG2 (fp2Wire 48)).toOption == some fp2
#guard (encode .blsG2 fp2).toOption == some (fp2Wire 48)
#guard (decodeBnG2 (writeBE 96 1 ++ writeBE 32 Group.bnG1.prime)).toOption.isNone
#guard (decode .blsG2 (writeBE 48 Group.blsG2.prime ++ writeBE 144 1)).toOption.isNone
#guard (encode .blsG1 (some ((Group.blsG1.prime,0),(0,0)))).toOption.isNone

-- Every encoded valid G1 or G2 input keeps its value through addition with infinity.
example (g : Group) (p : Point) (b : ByteArray)
    (enc : encode g p = .ok b) (curve : onCurve g p = true) :
    (decode g b >>= fun x => checkedAdd g x none) = .ok p := by
  rw [decode_encode g enc]
  exact identity g p curve

end PointCodecTests
#assert_module_standard_axioms
