import SorobanLean.Host.ScValDecode

namespace SorobanLean.Host.InvokeContractXdr

open ScValDecode (Error Parsed Reader ReadsBytes ReadsEncoding readBE readU32 readOpaque
  readToEnd readValueList xdrDepthLimit reads_be reads_u32 reads_opaque reads_step reads_map
  reads_encoded_value_list)
open ScValEncode (writeBE writeU32 encodeOpaque appendVector)

/-- The contract-address arm of the public HostFunction. A syntactically valid
argument that cannot become a guest Val is retained as a conversion error. -/
structure Invocation where
  contract : BitVec 256
  functionName : ByteArray
  arguments : Parsed (List RuntimeVal)

-- HostFunction, InvokeContractArgs, and VecM consume one level each.
def argumentDepth := xdrDepthLimit - 3

private def expectTag (expected : Nat) (other : Nat → Error) : Reader Unit := do
  let tag ← readU32
  unless tag = expected do throw (other tag)

/-- The shared InvokeContractArgs body after its address has been read. -/
def readCall (contract : BitVec 256) (depth : Nat) : Reader Invocation := do
  let functionName ← readOpaque depth 32
  let arguments ← readValueList (depth - 1) (← readU32)
  return ⟨contract, functionName, arguments⟩

def read : Reader Invocation := do
  expectTag 0 (fun tag => if tag ≤ 3 then .unsupportedType else .invalidInput)
  expectTag 1 (fun tag => if tag ≤ 4 then .unsupportedType else .invalidInput)
  let contract := BitVec.ofNat 256 (← readBE 32)
  readCall contract (xdrDepthLimit - 2)

def decode (bytes : ByteArray) : Except Error Invocation :=
  readToEnd read bytes

/-- Canonical XDR encoding of a contract-address InvokeContract call. -/
def encode (contract : BitVec 256) (functionName : ByteArray) (args : List RuntimeVal) : ByteArray :=
  writeU32 0 ++ (writeU32 1 ++ (writeBE 32 contract.toNat ++ (encodeOpaque functionName ++
    (writeU32 args.length ++ appendVector args ByteArray.empty))))

private theorem reads_tag (tag : Nat) (fits : tag < 2 ^ 32) :
    ReadsBytes (expectTag tag other) (writeU32 tag) () := by
  unfold expectTag
  refine reads_step (reads_u32 tag fits) ByteArray.append_empty.symm ?_
  simpa using ScValDecode.reads_pure ()

/-- Any canonical invocation with representable arguments decodes to the
encoded destination, symbol, and complete argument list. -/
theorem decode_encode (contract : BitVec 256) (functionName : ByteArray)
    (args : List RuntimeVal) (symbolLength : functionName.size ≤ 32)
    (count : args.length < 2 ^ 32) (encoded : ∀ arg ∈ args, ReadsEncoding argumentDepth arg) :
    decode (encode contract functionName args) = .ok ⟨contract, functionName, .ok args⟩ := by
  apply ScValDecode.read_to_end_of_reads
  unfold read encode
  refine reads_step (reads_tag 0 (by decide)) rfl ?_
  refine reads_step (reads_tag 1 (by decide)) rfl ?_
  refine reads_step (reads_be 32 contract.toNat contract.isLt) rfl ?_
  simp only [BitVec.ofNat_toNat]
  unfold readCall
  refine reads_step (reads_opaque functionName (by decide) (by omega) symbolLength) rfl ?_
  refine reads_step (reads_u32 args.length count) rfl ?_
  exact reads_map (reads_encoded_value_list args encoded) (Invocation.mk contract functionName)

end SorobanLean.Host.InvokeContractXdr
