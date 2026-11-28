import SorobanLean.Host.LedgerContext
import SorobanLean.Host.ScValDecode
import SorobanLean.Host.Sha256
import SorobanLean.Host.StrKey

namespace SorobanLean.Host.ContractId

open ScValEncode (writeBE writeU32)

abbrev NetworkId := LedgerContext.NetworkId
abbrev Id := BitVec 256

/-- The three arms of the XDR Asset union. The fixed-width asset code is preserved
as raw bytes, including zero bytes and non-ASCII values. -/
inductive Asset where
  | native
  | credit4 (code : BitVec 32) (issuer : BitVec 256)
  | credit12 (code : BitVec 96) (issuer : BitVec 256)
  deriving DecidableEq, Repr

def encodeAsset : Asset → ByteArray
  | .native => writeU32 0
  | .credit4 code issuer => writeU32 1 ++ writeBE 4 code.toNat ++ writeU32 0 ++ writeBE 32 issuer.toNat
  | .credit12 code issuer => writeU32 2 ++ writeBE 12 code.toNat ++ writeU32 0 ++ writeBE 32 issuer.toNat

def Asset.xdrSize : Asset → Nat
  | .native => 4
  | .credit4 .. => 44
  | .credit12 .. => 52

@[simp] theorem encode_asset_size (asset : Asset) : (encodeAsset asset).size = asset.xdrSize := by
  cases asset <;> simp [encodeAsset, Asset.xdrSize, writeU32]

private def readIssuer : ScValDecode.Reader (BitVec 256) := do
  let keyType ← ScValDecode.readU32
  unless keyType = 0 do throw .invalidInput
  return BitVec.ofNat 256 (← ScValDecode.readBE 32)

def readAsset : ScValDecode.Reader Asset := do
  match ← ScValDecode.readU32 with
  | 0 => return .native
  | 1 => return .credit4 (BitVec.ofNat 32 (← ScValDecode.readBE 4)) (← readIssuer)
  | 2 => return .credit12 (BitVec.ofNat 96 (← ScValDecode.readBE 12)) (← readIssuer)
  | _ => throw .invalidInput

def decodeAsset (bytes : ByteArray) : Except ScValDecode.Error Asset := do
  let (asset, next) ← readAsset.run ⟨bytes, 0⟩
  if next.offset = bytes.size then return asset
  else throw .invalidInput

theorem decode_asset_consumed (input : ByteArray) (asset : Asset) (next : ScValDecode.Cursor)
    (parsed : readAsset.run ⟨input, 0⟩ = .ok (asset, next))
    (consumed : next.offset = input.size) : decodeAsset input = .ok asset := by
  simp [decodeAsset, parsed, consumed, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem decode_asset_trailing (input : ByteArray) (asset : Asset) (next : ScValDecode.Cursor)
    (parsed : readAsset.run ⟨input, 0⟩ = .ok (asset, next))
    (trailing : next.offset ≠ input.size) : decodeAsset input = .error .invalidInput := by
  simp [decodeAsset, parsed, trailing, Bind.bind, Except.bind]
  rfl

private theorem read_asset_word (before after : ByteArray) (width value : Nat)
    (fits : value < 256 ^ width) :
    (ScValDecode.readBE width) ⟨before ++ writeBE width value ++ after, before.size⟩ =
      .ok (value, ⟨before ++ writeBE width value ++ after, before.size + width⟩) := by
  simpa [ScValDecode.Cursor, StateT.run, Nat.mod_eq_of_lt fits] using
    ScValDecode.readBE_written before after width value

private theorem read_asset_tag (tag : Nat) (after : ByteArray) (fits : tag < 256 ^ 4) :
    ScValDecode.readU32 ⟨writeU32 tag ++ after, 0⟩ =
      .ok (tag, ⟨writeU32 tag ++ after, 4⟩) := by
  simpa [ScValDecode.readU32, writeU32] using
    read_asset_word ByteArray.empty after 4 tag fits

private theorem read_asset_credit_fields (tag width code : Nat) (issuer : BitVec 256)
    (tagFits : tag < 256 ^ 4) (codeFits : code < 256 ^ width) :
    let bytes := writeU32 tag ++ writeBE width code ++ writeU32 0 ++ writeBE 32 issuer.toNat
    ScValDecode.readU32 ⟨bytes, 0⟩ = .ok (tag, ⟨bytes, 4⟩) ∧
    ScValDecode.readBE width ⟨bytes, 4⟩ = .ok (code, ⟨bytes, 4 + width⟩) ∧
    readIssuer ⟨bytes, 4 + width⟩ = .ok (issuer, ⟨bytes, 4 + width + 4 + 32⟩) := by
  dsimp only
  let header := writeU32 tag ++ writeBE width code
  let bytes := header ++ writeU32 0 ++ writeBE 32 issuer.toNat
  refine ⟨?_, ?_, ?_⟩
  · simpa [ByteArray.append_assoc] using
      read_asset_tag tag (writeBE width code ++ writeU32 0 ++ writeBE 32 issuer.toNat) tagFits
  · simpa [writeU32, ByteArray.append_assoc] using
      read_asset_word (writeU32 tag) (writeU32 0 ++ writeBE 32 issuer.toNat) width code codeFits
  · have keyTypeRead : ScValDecode.readU32 ⟨bytes, 4 + width⟩ =
        .ok (0, ⟨bytes, 4 + width + 4⟩) := by
      simpa [bytes, header, ScValDecode.readU32, writeU32] using
        read_asset_word header (writeBE 32 issuer.toNat) 4 0 (by decide)
    have issuerRead : ScValDecode.readBE 32 ⟨bytes, 4 + width + 4⟩ =
        .ok (issuer.toNat, ⟨bytes, 4 + width + 4 + 32⟩) := by
      simpa [bytes, header, writeU32] using
        read_asset_word (header ++ writeU32 0) ByteArray.empty 32 issuer.toNat issuer.isLt
    change readIssuer ⟨bytes, 4 + width⟩ = .ok (issuer, ⟨bytes, 4 + width + 4 + 32⟩)
    simp [readIssuer, StateT.bind, StateT.pure, keyTypeRead, issuerRead, Bind.bind, Except.bind,
      Pure.pure, Except.pure]

/-- Decoding canonical Asset XDR preserves every bit of the asset code and issuer. -/
@[simp] theorem decode_encode_asset (asset : Asset) : decodeAsset (encodeAsset asset) = .ok asset := by
  apply decode_asset_consumed _ _ ⟨encodeAsset asset, asset.xdrSize⟩
  · cases asset with
    | native =>
      have tagRead : ScValDecode.readU32 ⟨writeU32 0, 0⟩ = .ok (0, ⟨writeU32 0, 4⟩) := by
        simpa using read_asset_tag 0 ByteArray.empty (by decide)
      simp [readAsset, encodeAsset, Asset.xdrSize, StateT.run, StateT.bind, StateT.pure,
        tagRead, Bind.bind, Except.bind, Pure.pure, Except.pure]
    | credit4 code issuer =>
      obtain ⟨tagRead, codeRead, issuerRead⟩ :=
        read_asset_credit_fields 1 4 code.toNat issuer (by decide) code.isLt
      simp [readAsset, encodeAsset, Asset.xdrSize, StateT.run, StateT.bind, StateT.pure,
        tagRead, codeRead, issuerRead, Bind.bind, Except.bind, Pure.pure, Except.pure]
    | credit12 code issuer =>
      obtain ⟨tagRead, codeRead, issuerRead⟩ :=
        read_asset_credit_fields 2 12 code.toNat issuer (by decide) code.isLt
      simp [readAsset, encodeAsset, Asset.xdrSize, StateT.run, StateT.bind, StateT.pure,
        tagRead, codeRead, issuerRead, Bind.bind, Except.bind, Pure.pure, Except.pure]
  · simp

inductive Preimage where
  | fromAddress (address : StrKey.Address) (salt : BitVec 256)
  | fromAsset (asset : Asset)
  deriving DecidableEq, Repr

def encodeAddress : StrKey.Address → ByteArray
  | .account key => writeU32 0 ++ writeU32 0 ++ writeBE 32 key.toNat
  | .contract id => writeU32 1 ++ writeBE 32 id.toNat

/-- XDR for the inner ContractIdPreimage union, without a network or envelope prefix. -/
def encodePreimageBody : Preimage → ByteArray
  | .fromAddress address salt => writeU32 0 ++ encodeAddress address ++ writeBE 32 salt.toNat
  | .fromAsset asset => writeU32 1 ++ encodeAsset asset

/-- XDR HashIdPreimage::ContractId with envelope discriminant 8. -/
def encodePreimage (network : NetworkId) (preimage : Preimage) : ByteArray :=
  writeU32 8 ++ ⟨network.toArray⟩ ++ encodePreimageBody preimage

theorem encode_account_preimage (network : NetworkId) (key salt : BitVec 256) :
    encodePreimage network (.fromAddress (.account key) salt) =
      writeU32 8 ++ ⟨network.toArray⟩ ++ writeU32 0 ++
        (writeU32 0 ++ writeU32 0 ++ writeBE 32 key.toNat) ++ writeBE 32 salt.toNat := by
  simp [encodePreimage, encodePreimageBody, encodeAddress, ByteArray.append_assoc]

theorem encode_contract_preimage (network : NetworkId) (id salt : BitVec 256) :
    encodePreimage network (.fromAddress (.contract id) salt) =
      writeU32 8 ++ ⟨network.toArray⟩ ++ writeU32 0 ++
        (writeU32 1 ++ writeBE 32 id.toNat) ++ writeBE 32 salt.toNat := by
  simp [encodePreimage, encodePreimageBody, encodeAddress, ByteArray.append_assoc]

theorem encode_asset_preimage (network : NetworkId) (asset : Asset) :
    encodePreimage network (.fromAsset asset) =
      writeU32 8 ++ ⟨network.toArray⟩ ++ writeU32 1 ++ encodeAsset asset := by
  simp [encodePreimage, encodePreimageBody, ByteArray.append_assoc]

def derive (network : NetworkId) (preimage : Preimage) : Id :=
  BitVec.ofNat 256 (Int256Codec.bigEndianNat (Sha256.digest (encodePreimage network preimage)))

private theorem fixed_width_roundtrip (bytes : ByteArray) (size : bytes.size = 32) :
    Int256Codec.u256_val_to_be_bytes (BitVec.ofNat 256 (Int256Codec.bigEndianNat bytes)) = bytes := by
  have parsed : Int256Codec.u256_val_from_be_bytes bytes =
      .ok (BitVec.ofNat 256 (Int256Codec.bigEndianNat bytes)) := by
    change (if bytes.size = 32
      then Except.ok (BitVec.ofNat 256 (Int256Codec.bigEndianNat bytes))
      else Except.error Int256Codec.Error.unexpectedSize) = _
    rw [ite_eq_left size]
  have roundtrip := Int256Codec.u256_be_bytes_roundtrip_of_size bytes size
  rw [parsed] at roundtrip
  exact Except.ok.inj roundtrip

theorem derive_has_digest_bytes (network : NetworkId) (preimage : Preimage) :
    Int256Codec.u256_val_to_be_bytes (derive network preimage) =
      Sha256.digest (encodePreimage network preimage) :=
  fixed_width_roundtrip _ (Sha256.digest_size _)

end SorobanLean.Host.ContractId
