import NativeStorageHas.StorageAdmission

namespace NativeStorageHas.ResourceXdr

open Aeneas.Std
open SorobanLean.Host
open ScValDecode (Reader ReadsBytes readU32 readBE takeBytes reads_pure reads_step reads_u32)
open Code.host.error (HostError)
open Code.stellar_xdr.generated.ledger_key (LedgerKey)
open Code.stellar_xdr.generated.account_id (AccountId)
open Code.stellar_xdr.generated.claimable_balance_id (ClaimableBalanceId)
open Code.stellar_xdr.generated.sc_address (ScAddress)
open Code.stellar_xdr.generated.trust_line_asset (TrustLineAsset)
open StorageAdmission (ResourceFootprint)

private def readArray (size : Usize) : Reader (Aeneas.Std.Array U8 size) := do
  let bytes ← takeBytes size.val
  let words : List U8 := bytes.data.toList.map fun byte => ⟨byte.toBitVec⟩
  if fits : words.length = size.val then return Aeneas.Std.Array.from words fits
  else throw .invalidInput

private def expectTag (tag : Nat) : Reader Unit := do
  unless (← readU32) = tag do throw .invalidInput

private def readAccount : Reader AccountId := do
  expectTag 0
  return .PublicKeyTypeEd25519 (← readArray 32#usize)

private def readClaimableBalance : Reader ClaimableBalanceId := do
  expectTag 0
  return .ClaimableBalanceIdTypeV0 (← readArray 32#usize)

private def readOwner : Reader ScAddress := do
  match ← readU32 with
  | 0 => return .Account (← readAccount)
  | 1 => return .Contract (← readArray 32#usize)
  | 2 =>
    let id : U64 := ⟨BitVec.ofNat 64 (← readBE 8)⟩
    return .MuxedAccount ⟨id, ← readArray 32#usize⟩
  | 3 => return .ClaimableBalance (← readClaimableBalance)
  | 4 => return .LiquidityPool (← readArray 32#usize)
  | _ => throw .invalidInput

private def readTrustLineAsset : Reader TrustLineAsset := do
  match ← readU32 with
  | 0 => return .Native
  | 1 =>
    let code ← readArray 4#usize
    return .CreditAlphanum4 ⟨code, ← readAccount⟩
  | 2 =>
    let code ← readArray 12#usize
    return .CreditAlphanum12 ⟨code, ← readAccount⟩
  | 3 => return .PoolShare (← readArray 32#usize)
  | _ => throw .invalidInput

/-- Resource, footprint, VecM, LedgerKey and its ContractData arm each
consume one level before the SCVal field is parsed. The two storage-only
keys have no guest value and use their canonical storage encoding. -/
private def readKeyScVal : Reader ByteArray := do
  let before ← get
  let parsed ← ScValDecode.readValue (ScValDecode.xdrDepthLimit - 5)
  let after ← get
  let raw := before.bytes.extract before.offset after.offset
  match parsed with
  | .ok value => return ScValEncode.encode value
  | .error _ =>
    match ScValCompare.decodeKeyScVal raw with
    | some .instanceMarker | some (.nonce _) => return raw
    | _ => throw .unsupportedType

/-- Account, Trustline, ContractData and ContractCode are the enforcing
storage key kinds. Other XDR ledger-key variants remain a separate domain. -/
def readLedgerKey : Reader LedgerKey := do
  match ← readU32 with
  | 0 => return .Account ⟨← readAccount⟩
  | 1 =>
    let account ← readAccount
    return .Trustline ⟨account, ← readTrustLineAsset⟩
  | 6 =>
    let owner ← readOwner
    let key ← readKeyScVal
    match ← readU32 with
    | 0 => return .ContractData ⟨owner, key, .Temporary⟩
    | 1 => return .ContractData ⟨owner, key, .Persistent⟩
    | _ => throw .invalidInput
  | 7 => return .ContractCode ⟨← readArray 32#usize⟩
  | 2 | 3 | 4 | 5 | 8 | 9 => throw .unsupportedType
  | _ => throw .invalidInput

private def readKeys : Nat → Reader (List LedgerKey)
  | 0 => pure []
  | count + 1 => do
    let key ← readLedgerKey
    return key :: (← readKeys count)

private def readKeyList : Reader (List LedgerKey) := do
  readKeys (← readU32)

private def readLimits : Reader Unit := do
  let _ ← readU32
  let _ ← readU32
  let _ ← readU32
  return ()

def readResources : Reader ResourceFootprint := do
  let readOnly ← readKeyList
  let readWrite ← readKeyList
  -- Instructions, disk-read bytes and write bytes do not affect admission.
  readLimits
  return ⟨readOnly, readWrite⟩

private def readToEnd (reader : Reader α) (bytes : ByteArray) : Except ScValDecode.Error α :=
  match reader.run ⟨bytes, 0⟩ with
  | .error error => .error error
  | .ok (footprint, cursor) =>
    if cursor.offset = bytes.size then .ok footprint else .error .invalidInput

def decode (bytes : ByteArray) : Except ScValDecode.Error ResourceFootprint :=
  readToEnd readResources bytes

def decodeSourceAccount (bytes : ByteArray) : Except HostError AccountId :=
  (readToEnd readAccount bytes).mapError fun
    | .exceededLimit => ⟨2, 5⟩
    | _ => ⟨8, 2⟩

/-- Keep the existing native projection for valid XDR variants outside this
reader's domain, so a valid unsupported key is not treated as malformed. -/
def decodeOr (remaining : ByteArray → Except HostError ResourceFootprint)
    (bytes : ByteArray) : Except HostError ResourceFootprint :=
  match decode bytes with
  | .ok footprint => .ok footprint
  | .error .exceededLimit => .error ⟨2, 5⟩
  | .error .invalidInput => .error ⟨8, 2⟩
  | .error _ => remaining bytes

theorem decoded_resources_bypass_projection
    (decoded : decode bytes = .ok footprint) :
    decodeOr remaining bytes = .ok footprint := by
  simp [decodeOr, decoded]

theorem decode_of_reads_resources (read : ReadsBytes readResources bytes footprint) :
    decode bytes = .ok footprint := by
  have parsed := read ByteArray.empty ByteArray.empty
  simp [ByteArray.empty_append, ByteArray.append_empty] at parsed
  simp [decode, readToEnd, parsed]

private def concat : List ByteArray → ByteArray
  | [] => ByteArray.empty
  | head :: tail => head ++ concat tail

private theorem reads_const_keys
    (keys : List.Forall₂ (ReadsBytes readLedgerKey) encoded declared) :
    ReadsBytes (readKeys declared.length) (concat encoded) declared := by
  induction keys with
  | nil => exact reads_pure []
  | cons first _ ih =>
    rw [List.length_cons, readKeys, concat]
    refine reads_step first rfl ?_
    exact reads_step ih ByteArray.append_empty.symm (reads_pure _)

private theorem reads_key_list
    (keys : List.Forall₂ (ReadsBytes readLedgerKey) encoded declared)
    (fits : declared.length < 2 ^ 32) :
    ReadsBytes readKeyList (ScValEncode.writeU32 declared.length ++ concat encoded) declared :=
  reads_step (reads_u32 _ fits) rfl (reads_const_keys keys)

/-- Byte-level XDR certificate for the represented footprint. Each vector
must carry the count it decodes, and the three trailing resource limits
must be read before the enclosing buffer is accepted. -/
theorem decode_declared_resources
    (ro : List.Forall₂ (ReadsBytes readLedgerKey) encodedReadOnly readOnly)
    (rw : List.Forall₂ (ReadsBytes readLedgerKey) encodedReadWrite readWrite)
    (roFits : readOnly.length < 2 ^ 32) (rwFits : readWrite.length < 2 ^ 32)
    (instructions diskRead writeBytes : BitVec 32) :
    decode ((ScValEncode.writeU32 readOnly.length ++ concat encodedReadOnly) ++
      ((ScValEncode.writeU32 readWrite.length ++ concat encodedReadWrite) ++
        (ScValEncode.writeU32 instructions.toNat ++
          (ScValEncode.writeU32 diskRead.toNat ++ ScValEncode.writeU32 writeBytes.toNat)))) =
      .ok ⟨readOnly, readWrite⟩ := by
  apply decode_of_reads_resources
  unfold readResources
  refine reads_step (reads_key_list ro roFits) rfl ?_
  refine reads_step (reads_key_list rw rwFits) rfl ?_
  refine reads_step (next := fun _ => pure _) (value := ()) (reader := readLimits)
    ?_ ByteArray.append_empty.symm (reads_pure _)
  unfold readLimits
  refine reads_step (reads_u32 _ instructions.isLt) rfl ?_
  refine reads_step (reads_u32 _ diskRead.isLt) rfl ?_
  exact reads_step (reads_u32 _ writeBytes.isLt) ByteArray.append_empty.symm (reads_pure ())

private def mixedResourceExample : ByteArray :=
  let word := ScValEncode.writeU32
  let hash := ByteArray.mk (Array.replicate 32 71)
  let account := word 0 ++ hash
  word 2 ++ (word 0 ++ account) ++ (word 7 ++ hash) ++
  word 2 ++ (word 1 ++ account ++ word 0) ++
    (word 6 ++ word 1 ++ hash ++ word 20 ++ word 1) ++
  word 8 ++ word 9 ++ word 10

#guard match decode mixedResourceExample with
  | .ok ⟨[.Account account, .ContractCode code], [.Trustline trust, .ContractData data]⟩ =>
    MapLookup.publicKeyBytes account.account_id == List.replicate 32 71 &&
    MapLookup.keyBytes code.hash == List.replicate 32 71 &&
    MapLookup.publicKeyBytes trust.account_id == List.replicate 32 71 &&
    data.key == ScValEncode.writeU32 20
  | _ => false

#guard match decode (mixedResourceExample.extract 0 (mixedResourceExample.size - 1)) with
  | .error .exceededLimit => true
  | _ => false

#guard match decode (mixedResourceExample ++ ScValEncode.writeU32 0) with
  | .error .invalidInput => true
  | _ => false

end NativeStorageHas.ResourceXdr
