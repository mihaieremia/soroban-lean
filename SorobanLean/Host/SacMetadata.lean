import SorobanLean.Host.GuestObjects
import SorobanLean.Host.SacClassic

namespace SorobanLean.Host.SacMetadata

open SorobanLean.Wasm (Trap)

abbrev Id := ContractId.Id
abbrev Store := Storage.State Id RuntimeVal GuestObjects.VectorEntry
abbrev Context := Storage.Context Id RuntimeVal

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

private def unexpectedType : Trap := .hostError 8 8

def decodeAsset : RuntimeVal → Except Trap ContractId.Asset
  | .vector [.symbol tag] =>
    if tag = "Native".toUTF8 then .ok .native else .error (.hostError 8 2)
  | .vector [.symbol tag, .map [(.symbol codeKey, .string code), (.symbol issuerKey, .bytes rawIssuer)]] => do
    unless codeKey = "asset_code".toUTF8 && issuerKey = "issuer".toUTF8 do
      throw (.hostError 4 2)
    let issuer ← (Int256Codec.u256_val_from_be_bytes rawIssuer).mapError fun _ => .hostError 4 9
    if tag = "AlphaNum4".toUTF8 then
      if code.size = 4 then return .credit4 (BitVec.ofNat 32 (Int256Codec.bigEndianNat code)) issuer
      else throw (.hostError 4 9)
    else if tag = "AlphaNum12".toUTF8 then
      if code.size = 12 then return .credit12 (BitVec.ofNat 96 (Int256Codec.bigEndianNat code)) issuer
      else throw (.hostError 4 9)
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

def decodeText : RuntimeVal → Except Trap Text
  | .map [(.symbol decimalKey, .u32 _), (.symbol nameKey, .string name), (.symbol symbolKey, .string symbol)] =>
    if decimalKey = "decimal".toUTF8 && nameKey = "name".toUTF8 && symbolKey = "symbol".toUTF8 then
      .ok ⟨name, symbol⟩
    else .error (.hostError 4 2)
  | _ => .error unexpectedType

def read (ctx : Context) (store : Store) (key : RuntimeVal) : Except Trap RuntimeVal :=
  ((Storage.getContractData ctx store .instance key).mapError GuestStorage.errorTrap).map (·.value)

def asset (ctx : Context) (store : Store) : Except Trap ContractId.Asset :=
  (read ctx store assetKey).bind decodeAsset

def metadata (ctx : Context) (store : Store) : Except Trap Text :=
  (read ctx store metadataKey).bind decodeText

def administrator (ctx : Context) (store : Store) : Except Trap RuntimeVal := do
  match ← read ctx store adminKey with
  | value@(.address _) | value@(.contractAddress _) => return value
  | _ => throw unexpectedType

/-- The instance data produced by initialization of an already-validated asset. -/
def initialData (asset : ContractId.Asset) : List (RuntimeVal × RuntimeVal) :=
  [(assetKey, encodeAsset asset), (metadataKey, encodeText (text asset))] ++
    ((SacClassic.issuer asset).map fun key => [(adminKey, .address key)]).getD []

theorem decode_encode_text (value : Text) : decodeText (encodeText value) = .ok value := by
  cases value
  rfl

theorem decode_encode_asset (value : ContractId.Asset) : decodeAsset (encodeAsset value) = .ok value := by
  cases value with
  | native => rfl
  | credit4 code issuer =>
    have bound : code.toNat < 256 ^ 4 := code.isLt
    simp [encodeAsset, creditValue, symbolValue, decodeAsset, bytesOfCode,
      ScValEncode.write_be_nat, Nat.mod_eq_of_lt bound, Int256Codec.u256_be_bytes_roundtrip,
      Bind.bind, Except.bind, Except.mapError, Pure.pure, Except.pure]
  | credit12 code issuer =>
    have bound : code.toNat < 256 ^ 12 := code.isLt
    have distinct : "AlphaNum12".toByteArray ≠ "AlphaNum4".toByteArray := by decide
    simp [encodeAsset, creditValue, symbolValue, decodeAsset, bytesOfCode,
      ScValEncode.write_be_nat, Nat.mod_eq_of_lt bound, Int256Codec.u256_be_bytes_roundtrip, distinct,
      Bind.bind, Except.bind, Except.mapError, Pure.pure, Except.pure]

theorem native_metadata : text .native = ⟨"native".toUTF8, "native".toUTF8⟩ := rfl

end SorobanLean.Host.SacMetadata
