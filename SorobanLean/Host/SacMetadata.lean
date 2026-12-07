import SorobanLean.Host.LedgerState
import SorobanLean.Host.SacClassic
import SorobanLean.Host.SacContractBalance

namespace SorobanLean.Host.SacMetadata

abbrev Id := ContractId.Id
abbrev Store := LedgerState.Store
abbrev Context := LedgerState.StorageContext

def symbolValue (name : String) : RuntimeVal := .symbol name.toUTF8

def assetKey : RuntimeVal := .vector [symbolValue "AssetInfo"]
def adminKey : RuntimeVal := .vector [symbolValue "Admin"]
def metadataKey : RuntimeVal := symbolValue "METADATA"
def decimals : BitVec 32 := 7

private def bytesOfCode (width : Nat) (code : Nat) : ByteArray := ScValEncode.writeBE width code

private def creditValue (tag : String) (code : ByteArray) (issuer : Id) : RuntimeVal :=
  .vector [symbolValue tag, .map
    [(symbolValue "asset_code", .string code),
     (symbolValue "issuer", .bytes (Int256Codec.u256_val_to_be_bytes issuer))]]

def encodeAsset : ContractId.Asset → RuntimeVal
  | .native => .vector [symbolValue "Native"]
  | .credit4 code issuer => creditValue "AlphaNum4" (bytesOfCode 4 code.toNat) issuer
  | .credit12 code issuer => creditValue "AlphaNum12" (bytesOfCode 12 code.toNat) issuer

private def unexpectedType : HostError := HostError.unexpectedType

private def decodeCreditFields (payload : RuntimeVal) : Except HostError (ByteArray × Id) := do
  let .map fields := payload | throw unexpectedType
  let [(codeKey, codeVal), (issuerKey, issuerVal)] := fields | throw (.hostError 4 9)
  SacContractBalance.checkField "asset_code" codeKey
  SacContractBalance.checkField "issuer" issuerKey
  let .string code := codeVal | throw unexpectedType
  let .bytes rawIssuer := issuerVal | throw unexpectedType
  let issuer ← (Int256Codec.u256_val_from_be_bytes rawIssuer).mapError fun _ => .hostError 8 9
  return (code, issuer)

def decodeAsset : RuntimeVal → Except HostError ContractId.Asset
  | .vector items => do
    let head :: rest := items | throw (.hostError 4 1)
    let .symbol tag := head | throw unexpectedType
    if tag = "Native".toUTF8 then return .native
    else if tag = "AlphaNum4".toUTF8 || tag = "AlphaNum12".toUTF8 then
      let payload :: _ := rest | throw (.hostError 4 1)
      let (code, issuer) ← decodeCreditFields payload
      if tag = "AlphaNum4".toUTF8 then
        if code.size = 4 then return .credit4 (BitVec.ofNat 32 (Int256Codec.bigEndianNat code)) issuer
        else throw (.hostError 8 9)
      else
        if code.size = 12 then return .credit12 (BitVec.ofNat 96 (Int256Codec.bigEndianNat code)) issuer
        else throw (.hostError 8 9)
    else throw (.hostError 8 2)
  | _ => .error unexpectedType

private def hexDigit (value : Nat) : UInt8 :=
  UInt8.ofNat (if value < 10 then value + 48 else value + 87)

private def escape (byte : UInt8) : Array UInt8 :=
  let n := byte.toNat
  if n = 58 || n = 92 || n ≤ 32 || n ≥ 127 then
    #[92, 120, hexDigit (n / 16), hexDigit (n % 16)]
  else #[byte]

private def renderCode (width : Nat) (raw : ByteArray) : ByteArray := Id.run do
  let mut rendered := #[]
  for i in [:raw.size] do
    let byte := raw.data[i]!
    if byte = 0 && (width = 4 || i ≥ 5) then break
    rendered := rendered ++ escape byte
  return ⟨rendered⟩

structure Text where
  name : ByteArray
  symbol : ByteArray

private def creditText (width code : Nat) (issuer : Id) : Text :=
  let symbol := renderCode width (bytesOfCode width code)
  ⟨symbol ++ ":".toUTF8 ++ StrKey.encode (.account issuer), symbol⟩

def text : ContractId.Asset → Text
  | .native => ⟨"native".toUTF8, "native".toUTF8⟩
  | .credit4 code issuer => creditText 4 code.toNat issuer
  | .credit12 code issuer => creditText 12 code.toNat issuer

def encodeText (value : Text) : RuntimeVal :=
  .map [(symbolValue "decimal", .u32 decimals), (symbolValue "name", .string value.name),
    (symbolValue "symbol", .string value.symbol)]

def decodeText : RuntimeVal → Except HostError Text
  | .map fields => do
    let [(decimalKey, decimalVal), (nameKey, nameVal), (symbolKey, symbolVal)] := fields
      | throw (.hostError 4 9)
    SacContractBalance.checkField "decimal" decimalKey
    SacContractBalance.checkField "name" nameKey
    SacContractBalance.checkField "symbol" symbolKey
    let .u32 _ := decimalVal | throw unexpectedType
    let .string name := nameVal | throw unexpectedType
    let .string symbol := symbolVal | throw unexpectedType
    return ⟨name, symbol⟩
  | _ => .error unexpectedType

def read (ctx : Context) (store : Store) (key : RuntimeVal) : Except HostError RuntimeVal :=
  (Storage.getContractData ctx store .instance key).mapError HostError.ofStorageError

def asset (ctx : Context) (store : Store) : Except HostError ContractId.Asset :=
  (read ctx store assetKey).bind decodeAsset

def metadata (ctx : Context) (store : Store) : Except HostError Text :=
  (read ctx store metadataKey).bind decodeText

def administrator (ctx : Context) (store : Store) : Except HostError RuntimeVal := do
  match ← read ctx store adminKey with
  | value@(.address _) | value@(.contractAddress _) => return value
  | _ => throw unexpectedType

/-- The instance data produced by initialization of an already-validated asset. -/
def initialData (asset : ContractId.Asset) : List (RuntimeVal × RuntimeVal) :=
  [(assetKey, encodeAsset asset), (metadataKey, encodeText (text asset))] ++
    ((SacClassic.issuer asset).map fun key => [(adminKey, .address key)]).getD []

theorem decode_encode_text (value : Text) : decodeText (encodeText value) = .ok value := by cases value; rfl

theorem decode_encode_asset (value : ContractId.Asset) : decodeAsset (encodeAsset value) = .ok value := by
  cases value with
  | native => rfl
  | credit4 code issuer =>
    have hNat : "AlphaNum4".toByteArray ≠ "Native".toByteArray := by decide
    simp [encodeAsset, creditValue, symbolValue, decodeAsset, decodeCreditFields, hNat,
      SacContractBalance.checkField, bytesOfCode, ScValEncode.write_be_nat, Nat.mod_eq_of_lt code.isLt,
      Int256Codec.u256_be_bytes_roundtrip, Bind.bind, Except.bind, Except.mapError, Pure.pure, Except.pure]
  | credit12 code issuer =>
    have hNat : "AlphaNum12".toByteArray ≠ "Native".toByteArray := by decide
    have distinct : "AlphaNum12".toByteArray ≠ "AlphaNum4".toByteArray := by decide
    simp [encodeAsset, creditValue, symbolValue, decodeAsset, decodeCreditFields, hNat, distinct,
      SacContractBalance.checkField, bytesOfCode, ScValEncode.write_be_nat, Nat.mod_eq_of_lt code.isLt,
      Int256Codec.u256_be_bytes_roundtrip, Bind.bind, Except.bind, Except.mapError, Pure.pure, Except.pure]

theorem native_metadata : text .native = ⟨"native".toUTF8, "native".toUTF8⟩ := rfl

/-! ## Decoder Fidelity Regression Theorems -/

theorem decode_asset_empty_vector : decodeAsset (.vector []) = .error (.hostError 4 1) := rfl

theorem decode_asset_missing_payload : decodeAsset (.vector [symbolValue "AlphaNum4"]) = .error (.hostError 4 1) := by
  simp [decodeAsset, symbolValue, show "AlphaNum4".toByteArray ≠ "Native".toByteArray by decide, throw, throwThe, MonadExceptOf.throw]

theorem decode_asset_unknown_discriminant_before_map (payload : RuntimeVal) :
    decodeAsset (.vector [symbolValue "Other", payload]) = .error (.hostError 8 2) := by
  simp [decodeAsset, symbolValue, show "Other".toByteArray ≠ "Native".toByteArray by decide,
    show "Other".toByteArray ≠ "AlphaNum4".toByteArray by decide,
    show "Other".toByteArray ≠ "AlphaNum12".toByteArray by decide, throw, throwThe, MonadExceptOf.throw]

theorem decode_asset_bad_map_length : decodeAsset (.vector [symbolValue "AlphaNum4", .map []]) = .error (.hostError 4 9) := by
  simp [decodeAsset, decodeCreditFields, symbolValue, show "AlphaNum4".toByteArray ≠ "Native".toByteArray by decide,
    Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

theorem decode_asset_bad_issuer_size (raw : ByteArray) (h : raw.size ≠ 32) :
    decodeAsset (.vector [symbolValue "AlphaNum4",
      .map [(symbolValue "asset_code", .string (bytesOfCode 4 0)), (symbolValue "issuer", .bytes raw)]]) = .error (.hostError 8 9) := by
  have hspec := Int256Codec.u256_val_from_be_bytes_spec raw
  cases hdec : Int256Codec.u256_val_from_be_bytes raw with
  | ok _ => simp [hdec, h, Except.map] at hspec
  | error _ =>
    simp [decodeAsset, decodeCreditFields, SacContractBalance.checkField, symbolValue,
      show "AlphaNum4".toByteArray ≠ "Native".toByteArray by decide, hdec, Bind.bind, Except.bind, Except.mapError]

theorem decode_asset_bad_code_size (code : ByteArray) (issuer : Id) (h : code.size ≠ 4) :
    decodeAsset (.vector [symbolValue "AlphaNum4",
      .map [(symbolValue "asset_code", .string code), (symbolValue "issuer", .bytes (Int256Codec.u256_val_to_be_bytes issuer))]]) =
      .error (.hostError 8 9) := by
  simp [decodeAsset, decodeCreditFields, SacContractBalance.checkField, symbolValue,
    show "AlphaNum4".toByteArray ≠ "Native".toByteArray by decide, h, Int256Codec.u256_be_bytes_roundtrip,
    Bind.bind, Except.bind, Except.mapError, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

theorem decode_text_key_before_value_type (badKeyVal badVal : RuntimeVal) :
    decodeText (.map [(symbolValue "wrong", badVal), (symbolValue "name", badKeyVal),
      (symbolValue "symbol", .string ByteArray.empty)]) = .error (.hostError 4 2) := by
  simp [decodeText, SacContractBalance.checkField, symbolValue, show "wrong".toByteArray ≠ "decimal".toByteArray by decide, Bind.bind, Except.bind]

end SorobanLean.Host.SacMetadata
