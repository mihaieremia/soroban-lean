import SorobanLean.Host.Meter

namespace MeterTests
open SorobanLean.Host SorobanLean.Host.Meter SorobanLean.Host.Budget

/-- Per-row oracle from soroban-env-host 30.0.1 src/test/budget_metering.rs.
    Indices 70–94 have no observations in that tracker. Check input shape and
    zero batches for those rows, then test selected nonzero batches below. -/
private def checkRow (i : Nat) (kind : Cost) (n : UInt64) (input : Option UInt64)
    (cpu mem : UInt64) : Bool :=
  let r := request defaults kind input n
  kind.row.index.val == i && r.expectsInput == input.isSome &&
    r.cpu.evaluate n input == cpu && r.memory.evaluate n input == mem

theorem tracker_0 :
    checkRow 0 .WasmInsnExec 246 none 984 0 &&
    checkRow 1 .MemAlloc 1 (some 152) 453 168 &&
    checkRow 2 .MemCpy 1 (some 65) 50 0 &&
    checkRow 3 .MemCmp 1 (some 74) 53 0 &&
    checkRow 4 .DispatchHostFunction 176 none 51920 0 &&
    checkRow 5 .VisitObject 97 none 5820 0 &&
    checkRow 6 .ValSer 1 (some 49) 230 389 &&
    checkRow 7 .ValDeser 1 (some 103) 3846 309 &&
    checkRow 8 .ComputeSha256Hash 1 (some 193) 14210 0 &&
    checkRow 9 .ComputeEd25519PubKey 226 none 10038920 0 := rfl

theorem tracker_10 :
    checkRow 10 .VerifyEd25519Sig 1 (some 227) 714188 0 &&
    checkRow 11 .VmInstantiation 1 (some 147) 469979 138403 &&
    checkRow 12 .VmCachedInstantiation 1 (some 147) 41870 70869 &&
    checkRow 13 .InvokeVmFunction 47 none 91415 658 &&
    checkRow 14 .ComputeKeccak256Hash 1 (some 1) 6527 0 &&
    checkRow 15 .DecodeEcdsaCurve256Sig 1 none 711 0 &&
    checkRow 16 .RecoverEcdsaSecp256k1Key 1 none 2314804 181 &&
    checkRow 17 .Int256AddSub 1 none 4176 99 &&
    checkRow 18 .Int256Mul 1 none 5771 99 &&
    checkRow 19 .Int256Div 1 none 4680 99 := rfl

theorem tracker_20 :
    checkRow 20 .Int256Pow 1 none 10293 99 &&
    checkRow 21 .Int256Shift 1 none 2100 99 &&
    checkRow 22 .ChaCha20DrawBytes 1 (some 1) 1062 0 &&
    checkRow 23 .ParseWasmInstructions 1 (some 1) 73275 17614 &&
    checkRow 24 .ParseWasmFunctions 1 (some 1) 4224 370 &&
    checkRow 25 .ParseWasmGlobals 1 (some 1) 1377 104 &&
    checkRow 26 .ParseWasmTableEntries 1 (some 1) 234 49 &&
    checkRow 27 .ParseWasmTypes 1 (some 1) 8292 505 &&
    checkRow 28 .ParseWasmDataSegments 1 (some 1) 1854 227 &&
    checkRow 29 .ParseWasmElemSegments 1 (some 1) 2566 375 := rfl

theorem tracker_30 :
    checkRow 30 .ParseWasmImports 1 (some 1) 5483 806 &&
    checkRow 31 .ParseWasmExports 1 (some 1) 3354 284 &&
    checkRow 32 .ParseWasmDataSegmentBytes 1 (some 1) 0 2 &&
    checkRow 33 .InstantiateWasmInstructions 1 none 43030 70704 &&
    checkRow 34 .InstantiateWasmFunctions 1 (some 1) 59 114 &&
    checkRow 35 .InstantiateWasmGlobals 1 (some 1) 83 53 &&
    checkRow 36 .InstantiateWasmTableEntries 1 (some 1) 25 8 &&
    checkRow 37 .InstantiateWasmTypes 1 none 0 0 &&
    checkRow 38 .InstantiateWasmDataSegments 1 (some 1) 179 1012 &&
    checkRow 39 .InstantiateWasmElemSegments 1 (some 1) 331 106 := rfl

theorem tracker_40 :
    checkRow 40 .InstantiateWasmImports 1 (some 1) 6476 762 &&
    checkRow 41 .InstantiateWasmExports 1 (some 1) 2321 71 &&
    checkRow 42 .InstantiateWasmDataSegmentBytes 1 (some 1) 0 0 &&
    checkRow 43 .Sec1DecodePointUncompressed 1 none 1882 0 &&
    checkRow 44 .VerifyEcdsaSecp256r1Sig 1 none 3000906 0 &&
    checkRow 45 .Bls12381EncodeFp 1 none 661 0 &&
    checkRow 46 .Bls12381DecodeFp 1 none 985 0 &&
    checkRow 47 .Bls12381G1CheckPointOnCurve 1 none 1934 0 &&
    checkRow 48 .Bls12381G1CheckPointInSubgroup 1 none 730510 0 &&
    checkRow 49 .Bls12381G2CheckPointOnCurve 1 none 5921 0 := rfl

theorem tracker_50 :
    checkRow 50 .Bls12381G2CheckPointInSubgroup 1 none 1057822 0 &&
    checkRow 51 .Bls12381G1ProjectiveToAffine 1 none 92642 0 &&
    checkRow 52 .Bls12381G2ProjectiveToAffine 1 none 100742 0 &&
    checkRow 53 .Bls12381G1Add 1 none 7689 0 &&
    checkRow 54 .Bls12381G1Mul 1 none 3110211 0 &&
    checkRow 55 .Bls12381G1Msm 1 (some 1) 3083017 111576 &&
    checkRow 56 .Bls12381MapFpToG1 1 none 1020885 2776 &&
    checkRow 57 .Bls12381HashToG1 1 (some 1) 2638504 5896 &&
    checkRow 58 .Bls12381G2Add 1 none 25207 0 &&
    checkRow 59 .Bls12381G2Mul 1 none 9836091 0 := rfl

theorem tracker_60 :
    checkRow 60 .Bls12381G2Msm 1 (some 1) 9996543 221736 &&
    checkRow 61 .Bls12381MapFp2ToG2 1 none 1856539 1672 &&
    checkRow 62 .Bls12381HashToG2 1 (some 1) 6315508 3960 &&
    checkRow 63 .Bls12381Pairing 1 (some 1) 15503174 75176 &&
    checkRow 64 .Bls12381FrFromU256 1 none 1994 0 &&
    checkRow 65 .Bls12381FrToU256 1 none 1155 248 &&
    checkRow 66 .Bls12381FrAddSub 1 none 74 0 &&
    checkRow 67 .Bls12381FrMul 1 none 332 0 &&
    checkRow 68 .Bls12381FrPow 1 (some 1) 1273 1 &&
    checkRow 69 .Bls12381FrInv 1 none 35421 0 := rfl

theorem tracker_70 :
    checkRow 70 .Bn254EncodeFp 0 none 0 0 &&
    checkRow 71 .Bn254DecodeFp 0 none 0 0 &&
    checkRow 72 .Bn254G1CheckPointOnCurve 0 none 0 0 &&
    checkRow 73 .Bn254G2CheckPointOnCurve 0 none 0 0 &&
    checkRow 74 .Bn254G2CheckPointInSubgroup 0 none 0 0 &&
    checkRow 75 .Bn254G1ProjectiveToAffine 0 none 0 0 &&
    checkRow 76 .Bn254G1Add 0 none 0 0 &&
    checkRow 77 .Bn254G1Mul 0 none 0 0 &&
    checkRow 78 .Bn254Pairing 0 (some 0) 0 0 &&
    checkRow 79 .Bn254FrFromU256 0 none 0 0 := rfl

theorem tracker_80 :
    checkRow 80 .Bn254FrToU256 0 none 0 0 &&
    checkRow 81 .Bn254FrAddSub 0 none 0 0 &&
    checkRow 82 .Bn254FrMul 0 none 0 0 &&
    checkRow 83 .Bn254FrPow 0 (some 0) 0 0 &&
    checkRow 84 .Bn254FrInv 0 none 0 0 &&
    checkRow 85 .Bn254G1Msm 0 (some 0) 0 0 &&
    checkRow 86 .MlDsa44DecodeVerifyingKey 0 none 0 0 &&
    checkRow 87 .MlDsa65DecodeVerifyingKey 0 none 0 0 &&
    checkRow 88 .MlDsa87DecodeVerifyingKey 0 none 0 0 &&
    checkRow 89 .MlDsa44DecodeSignature 0 none 0 0 := rfl

theorem tracker_90 :
    checkRow 90 .MlDsa65DecodeSignature 0 none 0 0 &&
    checkRow 91 .MlDsa87DecodeSignature 0 none 0 0 &&
    checkRow 92 .VerifyMlDsa44Sig 0 (some 0) 0 0 &&
    checkRow 93 .VerifyMlDsa65Sig 0 (some 0) 0 0 &&
    checkRow 94 .VerifyMlDsa87Sig 0 (some 0) 0 0 := rfl

theorem lateRows :
    checkRow 85 .Bn254G1Msm 1 (some 2) 1834694 76651 &&
    checkRow 94 .VerifyMlDsa87Sig 1 (some 64) 1440261 0 := rfl

private def limit (cpu mem : UInt64) : State :=
  ⟨{limit := cpu}, {limit := mem}⟩

private def usage (s : State) := (s.cpu.net, s.memory.net)

private def info (timestamp : BitVec 64) : LedgerContext.Info :=
  ⟨30, 147, timestamp, Vector.replicate 32 0, 100⟩

theorem timestampBoundary :
    usage ((ledgerTimestamp (info (2^56 - 1))).invoke defaults 0 initial).2 = (295, 0) ∧
    usage ((ledgerTimestamp (info (2^56))).invoke defaults 0 initial).2 = (1232,104) :=
  ⟨rfl,rfl⟩

theorem byteRead :
    let read := bytesGet ⟨#[11, 99]⟩ 1
    read.invoke defaults 7 (limit 443 0) =
      (.ok (.ok 99), ⟨⟨443,443,443⟩,⟨0,0,0⟩⟩) ∧
    read.invoke defaults 7 (limit 442 0) =
      (.error (.hostError 7 5), ⟨⟨442,443,443⟩,⟨0,0,0⟩⟩) ∧
    (bytesBack Bytes.new).invoke defaults 0 (limit 415 0) =
      (.ok (.error .indexBounds), ⟨⟨415,415,415⟩,⟨0,0,0⟩⟩) :=
  ⟨rfl,rfl,rfl⟩

theorem objectAllocation :
    bytesNew.invoke defaults 0 (limit 1232 79) =
      (.error (.hostError 7 5), ⟨⟨1232,737,737⟩,⟨79,80,80⟩⟩) ∧
    bytesNew.invoke defaults 0 (limit 1232 103) =
      (.error (.hostError 7 5), ⟨⟨1232,1232,1232⟩,⟨103,104,104⟩⟩) :=
  ⟨rfl,rfl⟩

theorem hashCharges :
    let msg := ByteArray.mk #[0]
    usage ((sha256 msg).invoke defaults 0 initial).2 = (5571,152) ∧
    usage ((keccak256 msg).invoke defaults 0 initial).2 = (8408,152) ∧
    usage ((networkId (info 0)).invoke defaults 0 initial).2 = (1761,152) :=
  ⟨rfl,rfl,rfl⟩

theorem customSchedule :
    let rates : Schedule := fun _ => (⟨1,0⟩,⟨3,0⟩)
    usage ((bytesLen Bytes.new).invoke rates 2 initial).2 = (5,15) :=
  rfl

end MeterTests
#assert_module_standard_axioms
