import Lean
import SorobanLean.Host.GuestAuth
import SorobanLean.Host.GuestStorage
import SorobanLean.Host.Transaction
import SorobanLean.Wasm.Contract

open Lean SorobanLean.Wasm SorobanLean.Host

private def errorJson (kind : String) (detail : String := "") : Json :=
  Json.mkObj [("status", toJson "error"), ("kind", toJson kind), ("detail", toJson detail)]

private def printJson (json : Json) : IO Unit := IO.println json.compress

private def loadError : Contract.Error → Json
  | .binary error => errorJson "decode" (reprStr error)
  | .validation error => errorJson "validate" (reprStr error)
  | .metadata error => errorJson "metadata" (reprStr error)

private def hostErrorJson (kind code : UInt32) : Json :=
  let kinds := #["Contract", "WasmVm", "Context", "Storage", "Object", "Crypto",
    "Events", "Budget", "Value", "Auth"]
  let codes := #["ArithDomain", "IndexBounds", "InvalidInput", "MissingValue", "ExistingValue",
    "ExceededLimit", "InvalidAction", "InternalError", "UnexpectedType", "UnexpectedSize"]
  let kindName := kinds[kind.toNat]?.getD (toString kind)
  let codeJson := if kind = 0 then toJson code.toNat else toJson (codes[code.toNat]?.getD (toString code))
  Json.mkObj [("status", toJson "error"), ("kind", toJson kindName), ("code", codeJson)]

private def resultJson : Except Trap (BitVec 64) → Json
  | .ok result => Json.mkObj [("status", toJson "ok"), ("value", toJson (toString result.toNat))]
  | .error .unreachable => errorJson "unreachable"
  | .error (.hostError kind code) => hostErrorJson kind code
  | .error error => errorJson "execution" (reprStr error)

private def parseU64 (arg : String) : Except String (BitVec 64) := do
  let some value := arg.toNat? | throw arg
  if value ≥ 2^64 then throw arg
  return BitVec.ofNat 64 value

private def sourceAccount : SourceAccountAuth.Account :=
  0x0101010101010101010101010101010101010101010101010101010101010101

private def otherAccount : SourceAccountAuth.Account :=
  0x0202020202020202020202020202020202020202020202020202020202020202

private def parseAccount : String → Except String SourceAccountAuth.Account
  | "source" => .ok sourceAccount
  | "other" => .ok otherAccount
  | value => .error value

private def parseAuthValue (value : String) : Except String SourceAccountAuth.Value :=
  if value = "source" || value = "other" then (parseAccount value).map .address
  else (parseU64 value).map .u64

private def parseGrant (contractId : Auth.ContractId) (spec : String) :
    Except String (List (Auth.Tree SourceAccountAuth.Value)) := do
  if spec = "-" then return []
  (spec.splitOn "|").mapM fun entry => do
    let [name, args] := entry.splitOn ":" | throw entry
    if name.isEmpty then throw entry
    let values ← (if args.isEmpty then [] else args.splitOn ",").mapM parseAuthValue
    return .node ⟨contractId, name, values⟩ []

private inductive Request where
  | invoke (name : String) (args : Array (BitVec 64))
  | ttl (durability : Storage.Durability) (key : BitVec 64)

private def parseRequest (spec : String) : Except String Request := do
  let [name, rawArgs] := spec.splitOn ":" | throw spec
  if name.isEmpty then throw spec
  let args ← (if rawArgs.isEmpty then [] else rawArgs.splitOn ",").mapM parseU64
  if name != "@ttl" then return .invoke name args.toArray
  let [durability, key] := args | throw spec
  if durability = 0 then return .ttl .temporary key
  if durability = 1 then return .ttl .persistent key
  throw spec

private def storageContext : GuestStorage.Ctx :=
  { currentContract := (), footprint := fun _ => some .readWrite,
    temporaryMinLiveUntil := 15, persistentMinLiveUntil := 4095 }

private def execute (core : SorobanLean.Wasm.Module) (store : GuestStorage.Store) :
    Request → Except Trap (BitVec 64 × GuestStorage.Store)
  | .invoke name args => GuestStorage.runExport core storageContext store name args
  | .ttl durability key => do
    let some ttl := Storage.ttlAt store (storageContext.slot durability key)
      | throw (.hostError 3 3)
    return (BitVec.ofNat 64 ttl.toNat, store)

private def inspect {bytes : ByteArray} {ledger : UInt32} (loaded : Contract.Loaded bytes ledger) : Json :=
  let imports := loaded.core.imports.map fun entry =>
    Json.mkObj [("module", toJson entry.moduleName), ("field", toJson entry.fieldName),
      ("type_index", toJson entry.typeIndex)]
  let exports := loaded.core.exports.filterMap fun entry =>
    if entry.kind = .func then
      some (Json.mkObj [("name", toJson entry.name), ("index", toJson entry.index)])
    else none
  Json.mkObj [("status", toJson "ok"), ("ledger_protocol", toJson ledger.toNat),
    ("interface_protocol", toJson loaded.interfaceVersion.protocol.toNat),
    ("interface_prerelease", toJson loaded.interfaceVersion.preRelease.toNat),
    ("imports", .arr imports), ("function_exports", .arr exports)]

def main : List String → IO UInt32
  | ["--inspect", path] => do
    let bytes ← IO.FS.readBinFile path
    match Contract.load bytes with
    | .error error => printJson (loadError error); return 2
    | .ok loaded => printJson (inspect loaded); return 0
  | "--auth" :: path :: name :: who :: grant :: values => do
    let contractId : Auth.ContractId := 0
    let parsed : Except String
        (List GuestObjects.Scalar × List (Auth.Tree SourceAccountAuth.Value)) := do
      let actor ← parseAccount who
      let nums ← values.mapM parseU64
      return (.address actor :: nums.map .u64, ← parseGrant contractId grant)
    let (args, grants) ← match parsed with
      | .ok inputs => pure inputs
      | .error input => printJson (errorJson "invalidAuthRequest" input); return 2
    let bytes ← IO.FS.readBinFile path
    match Contract.load bytes with
    | .error error => printJson (loadError error); return 2
    | .ok loaded =>
      printJson (resultJson (GuestAuth.runExport loaded.core sourceAccount contractId grants name args))
      return 0
  | "--auth" :: _ => do
    IO.eprintln "usage: soroban-vm --auth <wasm> <export> <source|other> <grant-or-> [<u64>...]"
    return 2
  | "--sequence" :: path :: specs => do
    let requests ← match specs.mapM parseRequest with
      | .ok requests => pure requests
      | .error text => printJson (errorJson "invalidRequest" text); return 2
    let bytes ← IO.FS.readBinFile path
    match Contract.load bytes with
    | .error error => printJson (loadError error); return 2
    | .ok loaded =>
      let (results, _) := Transaction.run (execute loaded.core) (fun _ => none) requests
      printJson (.arr (results.map resultJson).toArray)
      return 0
  | path :: name :: values => do
    let args ← match values.mapM parseU64 with
      | .ok args => pure args.toArray
      | .error arg => printJson (errorJson "invalidU64" arg); return 2
    let bytes ← IO.FS.readBinFile path
    match Contract.load bytes with
    | .error error => printJson (loadError error); return 2
    | .ok loaded =>
      printJson (resultJson (GuestU64.runExport loaded.core name args))
      return 0
  | _ => do
    IO.eprintln "usage: soroban-vm <wasm> <export> [<u64>...]"
    IO.eprintln "       soroban-vm --sequence <wasm> <export>:<args> ..."
    IO.eprintln "       soroban-vm --inspect <wasm>"
    IO.eprintln "       soroban-vm --auth <wasm> <export> <source|other> <grant-or-> [<u64>...]"
    return 2
