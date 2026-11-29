import Lean
import SorobanLean.Host.AuthPayload
import SorobanLean.Host.ClassicAccountAuth
import SorobanLean.Host.GuestAuth
import SorobanLean.Host.GuestInt256
import SorobanLean.Host.GuestLedger
import SorobanLean.Host.GuestStorage
import SorobanLean.Host.LinkedLedger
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

private def parseU32 (arg : String) : Except String (BitVec 32) := do
  let some value := arg.toNat? | throw arg
  if value ≥ 2^32 then throw arg
  return BitVec.ofNat 32 value

private def parseU64 (arg : String) : Except String (BitVec 64) := do
  let some value := arg.toNat? | throw arg
  if value ≥ 2^64 then throw arg
  return BitVec.ofNat 64 value

private def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

private def parseHex (arg : String) : Except String ByteArray := do
  let rec collect : List Char → ByteArray → Except String ByteArray
    | [], bytes => .ok bytes
    | high :: low :: rest, bytes => do
      let some high := hexDigit high | throw arg
      let some low := hexDigit low | throw arg
      collect rest (bytes.push (UInt8.ofNat (16 * high + low)))
    | [_], _ => .error arg
  collect arg.toList ByteArray.empty

private def hexBytes (bytes : ByteArray) : String :=
  let digit := fun n : Nat => Char.ofNat (if n < 10 then 48 + n else 87 + n)
  String.ofList (bytes.data.toList.flatMap fun byte => [digit (byte.toNat / 16), digit (byte.toNat % 16)])

private def parseHash (arg : String) : Except String (BitVec 256) := do
  let bytes ← parseHex arg
  let .ok bits := Int256Codec.u256_val_from_be_bytes bytes | throw arg
  return bits

private def parseTypedArgDepth : Nat → String → Except String RuntimeVal
  | 0, arg => .error arg
  | depth + 1, arg => do
    let kind :: first :: rest := arg.splitOn ":" | throw arg
    let input := String.intercalate ":" (first :: rest)
    match kind with
    | "void" => if input.isEmpty then return .void else throw arg
    | "bool" =>
      if input = "true" then return .bool true
      else if input = "false" then return .bool false
      else throw arg
    | "error" =>
      let [rawKind, rawCode] := input.splitOn "/" | throw arg
      let kind ← parseU32 rawKind
      let code ← parseU32 rawCode
      return .error ⟨UInt32.ofBitVec kind, UInt32.ofBitVec code⟩
    | "i32" =>
      let some value := input.toInt? | throw arg
      if value < -(2^31 : Int) || value ≥ 2^31 then throw arg
      return .i32 (BitVec.ofInt 32 value)
    | "u32" =>
      return .u32 (← (parseU32 input).mapError fun _ => arg)
    | "u64" => return .u64 (← parseU64 input)
    | "i64" =>
      let some value := input.toInt? | throw arg
      if value < -(2^63 : Int) || value ≥ 2^63 then throw arg
      return .i64 (BitVec.ofInt 64 value)
    | "u128" =>
      let some value := input.toNat? | throw arg
      if value ≥ 2^128 then throw arg
      return .int128 .unsigned (BitVec.ofNat 128 value)
    | "i128" =>
      let some value := input.toInt? | throw arg
      if value < -(2^127 : Int) || value ≥ 2^127 then throw arg
      return .int128 .signed (BitVec.ofInt 128 value)
    | "u256" | "i256" =>
      let bits ← (parseHash input).mapError fun _ => arg
      return .int256 (if kind = "u256" then .unsigned else .signed) bits
    | "bytes" => return .bytes (← parseHex input)
    | "timepoint" => return .timepoint (← parseU64 input)
    | "duration" => return .duration (← parseU64 input)
    | "address" => return .address (← parseHash input)
    | "contract-address" => return .contractAddress (← parseHash input)
    | "muxed-account" | "muxed-contract" =>
      let [rawAddress, rawId] := input.splitOn ":" | throw arg
      let address ← parseHash rawAddress
      let id ← parseU64 rawId
      return if kind = "muxed-account" then .muxedAccount address id else .muxedContract address id
    | "string" => return .string (← parseHex input)
    | "executable-tag" => return .executableTag (← parseHex input)
    | "symbol" => return .symbol input.toUTF8
    | "vec" =>
      let .ok json := Json.parse input | throw arg
      let .ok items := json.getArr? | throw arg
      let values ← items.toList.mapM fun item => do
        let .ok typed := item.getStr? | throw arg
        parseTypedArgDepth depth typed
      return .vector values
    | "map" =>
      let .ok json := Json.parse input | throw arg
      let .ok entries := json.getArr? | throw arg
      let values ← entries.toList.mapM fun entry => do
        let .ok #[key, value] := entry.getArr? | throw arg
        let .ok keyText := key.getStr? | throw arg
        let .ok valueText := value.getStr? | throw arg
        return (← parseTypedArgDepth depth keyText, ← parseTypedArgDepth depth valueText)
      return .map values
    | _ => throw arg

private def parseTypedArg (arg : String) : Except String RuntimeVal :=
  parseTypedArgDepth (arg.length + 1) arg

private def typedItem (fields : String × Json) : Json :=
  Json.mkObj [("type", toJson fields.1), ("value", fields.2)]

mutual
  private def typedValueFields : RuntimeVal → String × Json
    | .void => ("void", toJson (""))
    | .bool value => ("bool", toJson (toString value))
    | .error error => ("error", toJson (s!"{error.kind.toNat}/{error.code.toNat}"))
    | .u32 bits => ("u32", toJson (toString bits.toNat))
    | .i32 bits => ("i32", toJson (toString bits.toInt))
    | .u64 bits => ("u64", toJson (toString bits.toNat))
    | .i64 bits => ("i64", toJson (toString bits.toInt))
    | .int128 .unsigned bits => ("u128", toJson (toString bits.toNat))
    | .int128 .signed bits => ("i128", toJson (toString bits.toInt))
    | .int256 .unsigned bits => ("u256", toJson (hexBytes (Int256Codec.u256_val_to_be_bytes bits)))
    | .int256 .signed bits => ("i256", toJson (hexBytes (Int256Codec.i256_val_to_be_bytes bits)))
    | .timepoint bits => ("timepoint", toJson (toString bits.toNat))
    | .duration bits => ("duration", toJson (toString bits.toNat))
    | .bytes bytes => ("bytes", toJson (hexBytes bytes))
    | .string bytes => ("string", toJson (hexBytes bytes))
    | .executableTag bytes => ("executable-tag", toJson (hexBytes bytes))
    | .address account => ("address", toJson (hexBytes (Int256Codec.u256_val_to_be_bytes account)))
    | .contractAddress id => ("contract-address", toJson (hexBytes (Int256Codec.u256_val_to_be_bytes id)))
    | .muxedAccount key id =>
      ("muxed-account", toJson s!"{hexBytes (Int256Codec.u256_val_to_be_bytes key)}:{id.toNat}")
    | .muxedContract hash id =>
      ("muxed-contract", toJson s!"{hexBytes (Int256Codec.u256_val_to_be_bytes hash)}:{id.toNat}")
    | .symbol bytes => ("symbol", toJson (String.fromUTF8! bytes))
    | .vector items => ("vec", Json.arr (typedVectorItems items).toArray)
    | .map entries => ("map", Json.arr (typedMapItems entries).toArray)

  private def typedVectorItems : List RuntimeVal → List Json
    | [] => []
    | item :: rest =>
      typedItem (typedValueFields item) :: typedVectorItems rest

  private def typedMapItems : List (RuntimeVal × RuntimeVal) → List Json
    | [] => []
    | (key, value) :: rest =>
      Json.arr #[typedItem (typedValueFields key), typedItem (typedValueFields value)] :: typedMapItems rest
end

private def typedResultJson : Except Trap RuntimeVal → Json
  | .error .unreachable => hostErrorJson 1 6
  | .error error => resultJson (.error error)
  | .ok value =>
    let (kind, json) := typedValueFields value
    Json.mkObj [("status", toJson "ok"), ("type", toJson kind), ("value", json)]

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

private def parseLedgerValue (arg : String) : Except String RuntimeVal :=
  match arg.splitOn ":" with
  | ["address", "source"] => .ok (.address sourceAccount)
  | ["address", "other"] => .ok (.address otherAccount)
  | _ => parseTypedArg arg

private def parseLedgerValues (spec : String) : Except String (List RuntimeVal) :=
  if spec.isEmpty then .ok []
  else (spec.splitOn ",").mapM parseLedgerValue

private def parseLedgerRequest (contractId : Auth.ContractId) (spec : String) :
    Except String GuestLedger.Request := do
  let [name, grants, rawArgs] := spec.splitOn "@" | throw spec
  if name.isEmpty then throw spec
  let args ← parseLedgerValues rawArgs
  let grants ← if grants = "-" then pure [] else
    (grants.splitOn "|").mapM fun entry => do
      let [function, rawValues] := entry.splitOn "=" | throw entry
      if function.isEmpty then throw entry
      let values ← parseLedgerValues rawValues
      return .node ⟨contractId, function, values⟩ []
  return ⟨name, args, grants⟩

private inductive LedgerStep where
  | invoke (request : GuestLedger.Request)
  | ttl (durability : Storage.Durability) (key : RuntimeVal)

private def parseLedgerStep (contractId : Auth.ContractId) (spec : String) :
    Except String LedgerStep :=
  match spec.splitOn "@" with
  | ["", "ttl", durability, key] => do
    let durability ← match durability with
      | "temporary" => pure Storage.Durability.temporary
      | "persistent" => pure Storage.Durability.persistent
      | _ => throw spec
    return .ttl durability (← parseLedgerValue key)
  | _ => (parseLedgerRequest contractId spec).map .invoke

private inductive ContractTtlStep where
  | inspect
  | invoke (request : GuestLedger.Request)

private def parseContractTtlStep (spec : String) : Except String ContractTtlStep :=
  match spec.splitOn "@" with
  | ["", "ttl"] => .ok .inspect
  | [name, rawArgs] => do
    if name.isEmpty then throw spec
    return .invoke ⟨name, ← parseLedgerValues rawArgs, []⟩
  | _ => .error spec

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

private def testStorageContext (contractId : α) : Storage.Context α κ :=
  { currentContract := contractId, footprint := fun _ => some .readWrite,
    temporaryMinLiveUntil := 15, persistentMinLiveUntil := 4095 }

private def storageContext : GuestStorage.Ctx := testStorageContext ()

private def typedLedgerContext : GuestLedger.Context :=
  let ledgerInfo : LedgerContext.Info := {
    protocolVersion := BitVec.ofNat 32 SorobanMeta.supportedLedgerProtocol.toNat
    sequence := 0
    timestamp := 0
    networkId := Vector.replicate 32 0
    maxEntryTtl := 6_312_000
  }
  -- The native oracle registers every fixture from the source account with zero salt.
  let contractId := ContractId.derive ledgerInfo.networkId (.fromAddress (.account sourceAccount) 0)
  { storage := testStorageContext contractId, source := sourceAccount, ledgerInfo := some ledgerInfo,
    ttlContext := testStorageContext () }

private def wasmCodeHash (bytes : ByteArray) : ContractTtl.Hash :=
  LinkedLedger.codeHash bytes

private def addFixtureContract (ctx : GuestLedger.Context) (state : ContractTtl.State)
    (id : Auth.ContractId) (hash : ContractTtl.Hash) : ContractTtl.State :=
  let deadline := some ctx.ttlContext.persistentMinLiveUntil
  let state := Storage.updateSlot state (ContractTtl.slot (.instance id))
    (some ⟨ContractTtl.Payload.instance (.wasm hash), deadline⟩)
  Storage.updateSlot state (ContractTtl.slot (.code hash))
    (some ⟨ContractTtl.Payload.wasmCode, deadline⟩)

private def fixtureLedger (ctx : GuestLedger.Context) (hash : ContractTtl.Hash) : GuestLedger.LedgerState :=
  { store := fun _ => none, contractTtl := addFixtureContract ctx (fun _ => none) ctx.contractId hash }

private def runExecutables (core : SorobanLean.Wasm.Module) (bytes : ByteArray)
    (specs : List String) : Except String Json := do
  let ctx := { typedLedgerContext with executableAccounts := fun key => .ok (key == sourceAccount) }
  let network := Vector.replicate 32 (0 : UInt8)
  let assetId := ContractId.derive network (.fromAsset .native)
  let salt : BitVec 256 := 0x0101010101010101010101010101010101010101010101010101010101010101
  let referenceId := ContractId.derive network (.fromAddress (.account sourceAccount) salt)
  let parseArgument : String → Except String RuntimeVal
    | "self" => .ok (.contractAddress ctx.contractId)
    | "account" => .ok (.address sourceAccount)
    | "sac" => .ok (.contractAddress assetId)
    | "reference" => .ok (.contractAddress referenceId)
    | input => parseLedgerValue input
  let requests ← specs.mapM fun spec => do
    let [name, rawArgs] := spec.splitOn "@" | throw spec
    if name.isEmpty then throw spec
    let args ← (if rawArgs.isEmpty then [] else rawArgs.splitOn ",").mapM parseArgument
    return (⟨name, args, []⟩ : GuestLedger.Request)
  let ledger := fixtureLedger ctx (wasmCodeHash bytes)
  -- The oracle uploads a second copy with an empty custom section named "x".
  let referenceHash := wasmCodeHash (bytes ++ ⟨#[0, 2, 1, 120]⟩)
  let reference := ⟨.contractAddress ctx.contractId, "external".toUTF8⟩
  let deadline := some ctx.ttlContext.persistentMinLiveUntil
  let put := fun state key payload =>
    Storage.updateSlot state (ContractTtl.slot key) (some ⟨payload, deadline⟩)
  let state := put ledger.contractTtl (.instance assetId) (.instance .stellarAsset)
  let state := put state (.code referenceHash) .wasmCode
  let state := put state (.reference reference)
    (.reference (Int256Codec.u256_val_to_be_bytes referenceHash))
  let state := put state (.instance referenceId) (.instance (.externalRef reference))
  let (results, _) := GuestLedger.runOnLedger core ctx { ledger with contractTtl := state } requests
  return .arr (results.map typedResultJson).toArray

private def parsePrngSeed (input : String) : Except String ChaCha20.Seed := do
  let bytes ← parseHex input
  if length : bytes.data.size = 32 then return ⟨bytes.data, length⟩
  else throw input

private def runTypedExport (ctx : GuestLedger.Context) (path name : String)
    (values : List String) : IO UInt32 := do
  let args ← match values.mapM parseTypedArg with
    | .ok inputs => pure inputs
    | .error input => printJson (errorJson "invalidInt256Argument" input); return 2
  let bytes ← IO.FS.readBinFile path
  match Contract.load bytes with
  | .error error => printJson (loadError error); return 2
  | .ok loaded =>
    let result := GuestLedger.runExportOnLedger loaded.core ctx 10000
      (fixtureLedger ctx (wasmCodeHash bytes)) ⟨name, args, []⟩
    printJson (typedResultJson (result.map Prod.fst))
    return 0

private def parseEventRequest (spec : String) : Except String GuestLedger.Request := do
  let .invoke name args ← parseRequest spec | throw spec
  return ⟨name, args.toList.map RuntimeVal.u64, []⟩

private def eventJson (event : GuestEvents.ContractEvent) : Json :=
  Json.mkObj [("type", toJson (if event.isSystem then "system" else "contract")),
    ("contract_id", toJson (hexBytes (Int256Codec.u256_val_to_be_bytes event.contractId))),
    ("topics", .arr (typedVectorItems event.topics).toArray),
    ("data", typedItem (typedValueFields event.data))]

private def eventResultJson : Except Trap GuestLedger.Invocation → Json
  | .ok invocation =>
    Json.mkObj [("result", typedResultJson (.ok invocation.value)),
      ("events", .arr (invocation.events.map eventJson))]
  | .error trap =>
    Json.mkObj [("result", typedResultJson (.error trap)), ("events", .arr #[])]

private def runEvents (core : SorobanLean.Wasm.Module) (hash : ContractTtl.Hash)
    (requests : List GuestLedger.Request) : Json :=
  let (results, _) := GuestLedger.runOnLedgerWithEvents core typedLedgerContext
    (fixtureLedger typedLedgerContext hash) requests
  .arr (results.map eventResultJson).toArray

private def parseLinkedGrant (address : String → Option Auth.ContractId)
    (parseArgument : String → Except String RuntimeVal) :
    Nat → Json → Except String (Auth.Tree RuntimeVal)
  | 0, _ => .error "grant tree exceeds 64 frames"
  | depth + 1, grant => do
    let target ← grant.getObjValAs? String "target"
    let some id := address target | throw s!"unknown linked grant target {target}"
    let name ← grant.getObjValAs? String "function"
    if name.isEmpty then throw "grant function must be nonempty"
    let args ← grant.getObjValAs? (List String) "args"
    let values ← args.mapM parseArgument
    let children ← grant.getObjValAs? (List Json) "children"
    return .node ⟨id, name, values⟩ (← children.mapM (parseLinkedGrant address parseArgument depth))

private def linkedOptions : List String →
    Except String (List String × Option ChaCha20.Seed × List String)
  | "--dependency" :: path :: rest =>
    (linkedOptions rest).map fun (paths, seed, steps) => (path :: paths, seed, steps)
  | "--dependency" :: [] => .error "dependency requires a Wasm file"
  | "--seed" :: value :: rest => do
    let seed ← parsePrngSeed value
    let (paths, repeated, steps) ← linkedOptions rest
    if repeated.isSome then throw "expected one --seed"
    return (paths, some seed, steps)
  | "--seed" :: [] => .error "seed requires 32 bytes of hex"
  | steps => .ok ([], none, steps)

private def runLinkedRequests (registry : LinkedLedger.Registry SorobanMeta.supportedLedgerProtocol)
    (ctx : GuestLedger.Context) (ledger : GuestLedger.LedgerState) (lookup : String → Option RuntimeVal)
    (specs : List String) : Except String Json := do
  let address := fun alias => match lookup alias with
    | some (.contractAddress id) => some id
    | _ => none
  let parseArgument := fun input =>
    match lookup input with
    | some value => .ok value
    | none => parseLedgerValue input
  let requests ← specs.mapM fun spec => do
    let (name, grants, rawArgs) ← match spec.splitOn "@" with
      | [name, rawArgs] => pure (name, [], rawArgs)
      | [name, rawGrants, rawArgs] => do
        let json ← Json.parse rawGrants
        let .arr grants := json | throw "grants must be a JSON array"
        let roots ← grants.toList.mapM (parseLinkedGrant address parseArgument 64)
        pure (name, roots, rawArgs)
      | _ => throw spec
    if name.isEmpty then throw spec
    let args ← (if rawArgs.isEmpty then [] else rawArgs.splitOn ",").mapM parseArgument
    return (⟨name, args, grants⟩ : GuestLedger.Request)
  let (results, _) := LinkedLedger.run registry ctx ledger requests
  return .arr (results.map eventResultJson).toArray

private def runLinked (caller : LinkedLedger.Artifact SorobanMeta.supportedLedgerProtocol)
    (dependencies : LinkedLedger.Registry SorobanMeta.supportedLedgerProtocol)
    (seed : Option ChaCha20.Seed) (specs : List String) : Except String Json := do
  let ctx := { typedLedgerContext with initialPrng := seed.map fun input =>
      (Protocol30Prng.setupBase input).base }
  let contracts := dependencies.zipIdx 1 |>.map fun (artifact, index) =>
    let salt := BitVec.ofNat 256
      (Int256Codec.bigEndianNat ⟨Array.replicate 32 (UInt8.ofNat index)⟩)
    let id := ContractId.derive (Vector.replicate 32 0) (.fromAddress (.account sourceAccount) salt)
    (if index = 1 then "callee" else s!"dep{index}", id, artifact.hash)
  let lookup := fun alias =>
    if alias = "self" then some (.contractAddress ctx.contractId)
    else (contracts.find? (·.1 == alias)).map fun (_, id, _) => RuntimeVal.contractAddress id
  let ledger := fixtureLedger ctx caller.hash
  let state := contracts.foldl (fun state (_, id, hash) =>
    addFixtureContract ctx state id hash) ledger.contractTtl
  runLinkedRequests (caller :: dependencies) ctx { ledger with contractTtl := state } lookup specs

private def runDelegatedAuth (checker : LinkedLedger.Artifact SorobanMeta.supportedLedgerProtocol)
    (specs : List String) : Except String Json := do
  let network : ContractId.NetworkId := Vector.replicate 32 0
  let contract := fun byte => ContractId.derive network
    (.fromAddress (.account sourceAccount)
      (BitVec.ofNat 256 (Int256Codec.bigEndianNat ⟨Array.replicate 32 byte⟩)))
  let account := contract 2
  let child := RuntimeVal.contractAddress (contract 3)
  let grandchild := RuntimeVal.contractAddress (contract 4)
  let self := RuntimeVal.contractAddress account
  -- The pinned native fixture signs its address-bound payload with the RFC 8032 test key.
  let publicKey ← parseHex "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"
  let proof ← parseHex "197261ca1e888440428f7426853c7680c9ce62f6f8554ded2e90b92019403077421f86bc05293a1926611f352b7870d47130877247ec5c586e6dca950fd8520c"
  let signerId := (ClassicAccountAuth.Signature.mk publicKey proof).signer
  let signer := RuntimeVal.address signerId
  let classicContext : SacClassic.Context := { footprint := fun _ => some .readWrite }
  let ctx := { typedLedgerContext with storage := testStorageContext account, classic := some classicContext }
  let ledger := fixtureLedger ctx checker.hash
  let refs := [contract 3, contract 4].foldl (fun state id =>
    addFixtureContract ctx state id checker.hash) ledger.contractTtl
  let classic := ({} : SacClassic.State).putAccount signerId
    { balance := 100000000, masterWeight := 1, mediumThreshold := 1 }
  let ledger := { ledger with contractTtl := refs, classic }
  let registry := [checker]
  let auth := LinkedLedger.runCheckAuth registry ctx 10000 32
    (ClassicAccountAuth.delegated classicContext) ledger
  let call := LinkedLedger.runExport registry ctx 10000 32 ledger
  let signature := fun (mode : BitVec 32) (args : List RuntimeVal) => RuntimeVal.vector (.u32 mode :: args)
  let leaf := DelegatedAccountAuth.Signer.node child (signature 0 []) []
  let context : List RuntimeVal := [
    .vector [.symbol "Contract".toUTF8, .map [
      (.symbol "args".toUTF8, .vector []),
      (.symbol "contract".toUTF8, .contractAddress (contract 1)),
      (.symbol "fn_name".toUTF8, .symbol "verify".toUTF8)]]]
  let check := fun mode args signers =>
    auth { account, payload := 0, signature := signature mode args, context, signers }
  let digest ← (AuthPayload.digest network (.withAddress (.contract account)) 0x7fffffffffffffff 1000
    (.node (.contract (.contract (contract 1)) "verify".toUTF8 []) [])).mapError reprStr
  let classicPayload := BitVec.ofNat 256 (Int256Codec.bigEndianNat digest)
  let checkClassic := fun valid =>
    let bytes := if valid then proof else ⟨proof.data.set! 0 0x18⟩
    let proof : ClassicAccountAuth.Signature := ⟨publicKey, bytes⟩
    auth { account, payload := classicPayload, signature := signature 1 [signer], context
           signers := some [.node signer (.vector [proof.toValue]) []] }
  let rows ← specs.mapM fun spec => do
    let result ← match spec with
      | "empty" => pure <| check 0 [] none
      | "empty_tree" => pure <| check 0 [] (some [])
      | "leaf" => pure <| check 1 [child] (some [leaf])
      | "chain" => pure <| check 1 [child] (some [
          .node child (signature 1 [grandchild])
            [.node grandchild (signature 5 [.bytes (Int256Codec.u256_val_to_be_bytes 0), .vector context]) []]])
      | "classic" => pure <| checkClassic true
      | "classic_bad_signature" => pure <| checkClassic false
      | "repeated" => pure <| check 2 [child] (some [leaf])
      | "undisclosed_v2" => pure <| check 3 [child] none
      | "undisclosed" => pure <| check 3 [child] (some [])
      | "child_fail" => pure <| check 1 [child] (some [.node child (signature 4 []) []])
      | "reentry" => pure <| check 1 [self] (some [.node self (signature 0 []) []])
      | "visible_outside" => pure <| call ⟨"visible", [], []⟩
      | "delegate_outside" => pure <| call ⟨"delegate", [child], []⟩
      | "reserved" => pure <| call ⟨"__check_auth", [], []⟩
      | _ => throw spec
    return eventResultJson (result.map Prod.fst)
  return .arr rows.toArray

private def parseLifecycleStep (ctx : GuestLedger.Context) (spec : String) :
    Except String LinkedLedger.HostFunction := do
  let [operation, raw] := spec.splitOn "@" | throw spec
  let parseArg := fun arg =>
    if arg == "self" then .ok (.contractAddress ctx.contractId) else parseLedgerValue arg
  match operation with
  | "upload" => return .uploadContractWasm (← parseHex raw)
  | "create" | "create-v2" =>
    let salt :: hash :: auth :: inputs := raw.splitOn "," | throw spec
    if operation == "create" && !inputs.isEmpty then
      throw "create has no constructor argument field"
    let preimage := ContractId.Preimage.fromAddress (.account ctx.source) (← parseHash salt)
    let executable := ContractTtl.Executable.wasm (← parseHash hash)
    let request : ContractCreation.Request := ⟨preimage, executable, ← inputs.mapM parseArg⟩
    let grants ← match auth with
      | "auth" => pure [.node (CreationAuth.frame request (.account ctx.source)) []]
      | "noauth" => pure []
      | _ => throw "expected auth or noauth for create"
    if operation == "create" then return .createContract preimage executable grants
    return .createContractV2 request grants
  | "invoke" =>
    let target :: name :: inputs := raw.splitOn "," | throw spec
    let address ← match ← parseArg target with
      | .contractAddress id => pure (StrKey.Address.contract id)
      | .address id => pure (StrKey.Address.account id)
      | _ => throw "invoke target must be an address"
    if name.isEmpty then throw spec
    return .invokeContract address ⟨name, ← inputs.mapM parseArg, []⟩
  | _ => throw spec

private def runLifecycle (driver : LinkedLedger.Artifact SorobanMeta.supportedLedgerProtocol)
    (specs : List String) : Except String Json := do
  let ctx := typedLedgerContext
  let steps ← specs.mapM (parseLifecycleStep ctx)
  let (results, _) := LinkedLedger.runHostFunctions [driver] ctx (fixtureLedger ctx driver.hash) steps
  return .arr (results.map eventResultJson).toArray

private def runLinkedSac (caller : LinkedLedger.Artifact SorobanMeta.supportedLedgerProtocol)
    (assetMode : String) (specs : List String) : Except String Json := do
  let issuer : BitVec 256 := 0x0303030303030303030303030303030303030303030303030303030303030303
  let fourth : BitVec 256 := 0x0404040404040404040404040404040404040404040404040404040404040404
  let asset : ContractId.Asset ← match assetMode with
    | "native" => pure .native
    | "credit" | "credit-admin" | "credit-trust" => pure (.credit4 0x44454d4f issuer)
    | _ => throw "expected native, credit, credit-admin, or credit-trust as asset mode"
  let adminMode := assetMode == "credit-admin"
  let trustMode := assetMode == "credit-trust"
  let sequence : UInt32 := if trustMode then 10 else 0
  let storage := { typedLedgerContext.storage with
    temporaryMinLiveUntil := sequence + 15
    persistentMinLiveUntil := sequence + 4095 }
  let ttlContext := { typedLedgerContext.ttlContext with
    temporaryMinLiveUntil := sequence + 15
    persistentMinLiveUntil := sequence + 4095 }
  let ledgerInfo := typedLedgerContext.ledgerInfo.map fun info => { info with sequence := sequence.toBitVec }
  let ctx := { typedLedgerContext with
    storage
    ttlContext
    ledgerInfo
    time := { sequence, maxLiveUntil := sequence + 6311999 }
    source := if adminMode then issuer else sourceAccount
    classic := some { footprint := fun _ => some .readWrite, baseReserve := 10, sequence } }
  let assetId := ContractId.derive (Vector.replicate 32 0) (.fromAsset asset)
  let ledger := fixtureLedger ctx caller.hash
  let lifecycle := Storage.updateSlot ledger.contractTtl (ContractTtl.slot (.instance assetId))
    (some ⟨.instance .stellarAsset, some ctx.ttlContext.persistentMinLiveUntil⟩)
  let store : GuestLedger.Store := (SacMetadata.initialData asset).foldl (fun store (key, value) =>
    Storage.updateSlot store ⟨assetId, .instance, key⟩ (some ⟨value, none⟩)) ledger.store
  let store := if trustMode then
    Storage.updateSlot store ⟨assetId, .temporary,
      SacAllowance.key (.address otherAccount) (.contractAddress ctx.contractId)⟩
      (some ⟨SacAllowance.encode ⟨15, 5⟩, some 100⟩)
    else store
  let classic := (({} : SacClassic.State).putAccount sourceAccount { balance := 1000 })
    |>.putAccount otherAccount { balance := 200 }
  let trustlineFlags : UInt32 := if adminMode then 5 else 1
  let classic := if asset = .native then classic else
    let funded := classic
      |>.putAccount issuer { balance := 1000, flags := if adminMode then 10 else 0 }
      |>.putAccount fourth { balance := 100 }
      |>.putTrustline asset otherAccount { balance := 200, limit := 220, flags := trustlineFlags }
      |>.putTrustline asset fourth { balance := 5, limit := 100, flags := if adminMode then 4 else 0 }
    if trustMode then funded else
      funded.putTrustline asset sourceAccount { balance := 500, limit := 1000, flags := trustlineFlags }
  let lookup : String → Option RuntimeVal
    | "self" => some (.contractAddress ctx.contractId)
    | "asset" => some (.contractAddress assetId)
    | "issuer" => (SacClassic.issuer asset).map .address
    | _ => none
  runLinkedRequests [caller] ctx ⟨store, lifecycle, classic⟩ lookup specs

private def executeLedgerStep (core : SorobanLean.Wasm.Module) (ctx : GuestLedger.Context)
    (ledger : GuestLedger.LedgerState) : LedgerStep → Except Trap (RuntimeVal × GuestLedger.LedgerState)
  | .invoke request => GuestLedger.runExportOnLedger core ctx 10000 ledger request
  | .ttl durability key => do
    GuestInt256.validateDecodedValue key
    unless GuestLedger.admissibleStorageKey key do throw (GuestStorage.errorTrap .invalidInput)
    let some ttl := Storage.ttlAt ledger.store (ctx.storage.slot durability key)
      | throw (.hostError 3 3)
    return (.u32 ttl.toBitVec, ledger)

private def executeContractTtlStep (core : SorobanLean.Wasm.Module) (ctx : GuestLedger.Context)
    (hash : ContractTtl.Hash) (ledger : GuestLedger.LedgerState) :
    ContractTtlStep → Except Trap (Json × GuestLedger.LedgerState)
  | .invoke request => do
    let (value, after) ← GuestLedger.runExportOnLedger core ctx 10000 ledger request
    return (typedResultJson (.ok value), after)
  | .inspect => do
    let some instanceTtl := Storage.ttlAt ledger.contractTtl (ContractTtl.slot (.instance ctx.contractId))
      | throw (.hostError 3 3)
    let some codeTtl := Storage.ttlAt ledger.contractTtl (ContractTtl.slot (.code hash))
      | throw (.hostError 3 3)
    return (Json.mkObj [("status", toJson "ok"), ("instance", toJson instanceTtl.toNat),
      ("code", toJson codeTtl.toNat)], ledger)

private def runContractTtl (core : SorobanLean.Wasm.Module) (hash : ContractTtl.Hash)
    (steps : List ContractTtlStep) : Json :=
  let ctx := typedLedgerContext
  let (results, _) := Transaction.run (executeContractTtlStep core ctx hash)
    (fixtureLedger ctx hash) steps
  .arr (results.map (fun
    | .ok json => json
    | .error trap => typedResultJson (.error trap))).toArray

private def contractTtlUsage :=
  "usage: soroban-vm --contract-ttl <wasm> <export>@<args>|@ttl ..."

private def ledgerContextUsage :=
  "usage: soroban-vm --ledger-context <sequence> <timestamp> <max-entry-ttl> " ++
    "<network-id-hex> <contract-id-hex> <wasm> <export>..."

private def parseContext (sequence timestamp maxTtl network contract : String) :
    Except String (LedgerContext.Info × Auth.ContractId) := do
  let sequence ← parseU32 sequence
  let timestamp ← parseU64 timestamp
  let maxEntryTtl ← parseU32 maxTtl
  let bytes ← parseHex network
  if length : bytes.data.size = 32 then
    let info : LedgerContext.Info := {
      protocolVersion := BitVec.ofNat 32 SorobanMeta.supportedLedgerProtocol.toNat
      sequence := sequence
      timestamp := timestamp
      networkId := ⟨bytes.data, length⟩
      maxEntryTtl := maxEntryTtl
    }
    return (info, ← parseHash contract)
  else throw network

private def runLedgerContext (core : SorobanLean.Wasm.Module) (hash : ContractTtl.Hash) (info : LedgerContext.Info)
    (contractId : Auth.ContractId) (exports : List String) : Except String Json := do
  let deadline := LedgerContext.checkedLiveUntilLedger info.sequence info.maxEntryTtl
  if deadline.isNone && core.imports.any (fun imported =>
      let group := GuestLedger.route imported
      group == some .storage || group == some .contractTtl) then
    throw "storage imports need a representable maximum live-until ledger"
  let sequence := UInt32.ofNat info.sequence.toNat
  let maxLiveUntil := UInt32.ofNat (deadline.getD info.sequence).toNat
  let storage := { testStorageContext contractId with
    temporaryMinLiveUntil := sequence
    persistentMinLiveUntil := sequence
  }
  let ctx : GuestLedger.Context := {
    storage := storage
    time := ⟨sequence, maxLiveUntil⟩
    source := sourceAccount
    ledgerInfo := some info
    ttlContext := { testStorageContext () with
      temporaryMinLiveUntil := sequence
      persistentMinLiveUntil := sequence }
  }
  let requests := exports.map fun name => (⟨name, [], []⟩ : GuestLedger.Request)
  let (results, _) := GuestLedger.runOnLedger core ctx (fixtureLedger ctx hash) requests
  return .arr (results.map typedResultJson).toArray

private def execute (core : SorobanLean.Wasm.Module) (store : GuestStorage.Store) :
    Request → Except Trap (BitVec 64 × GuestStorage.Store)
  | .invoke name args => GuestStorage.runExport core storageContext store name args
  | .ttl durability key => do
    let some ttl := Storage.ttlAt store (storageContext.slot durability key)
      | throw (.hostError 3 3)
    return (BitVec.ofNat 64 ttl.toNat, store)

private def valTypeName : ValType → String
  | .i32 => "i32"
  | .i64 => "i64"

private def inspect {bytes : ByteArray} {ledger : UInt32}
    (loaded : Contract.Loaded bytes ledger) : Except Trap Json := do
  let imports := loaded.core.imports.map fun entry =>
    Json.mkObj [("module", toJson entry.moduleName), ("field", toJson entry.fieldName),
      ("type_index", toJson entry.typeIndex)]
  let exports ← (loaded.core.exports.filter (·.kind == .func)).mapM fun entry => do
    let signature ← VM.functionType loaded.core entry.index
    return Json.mkObj [("name", toJson entry.name), ("index", toJson entry.index),
      ("defined", toJson (decide (loaded.core.imports.size ≤ entry.index))),
      ("parameters", toJson (signature.params.map valTypeName)),
      ("result", toJson (signature.result.map valTypeName))]
  let specs := loaded.core.custom.filterMap fun (name, contents) =>
    if name = "contractspecv0" then some (hexBytes contents) else none
  return Json.mkObj [("status", toJson "ok"), ("ledger_protocol", toJson ledger.toNat),
    ("interface_protocol", toJson loaded.interfaceVersion.protocol.toNat),
    ("interface_prerelease", toJson loaded.interfaceVersion.preRelease.toNat),
    ("imports", .arr imports), ("function_exports", .arr exports), ("contractspec_v0", toJson specs)]

def main : List String → IO UInt32
  | ["--inspect", path] => do
    let bytes ← IO.FS.readBinFile path
    match Contract.load bytes with
    | .error error => printJson (loadError error); return 2
    | .ok loaded =>
      match inspect loaded with
      | .error error => printJson (errorJson "inspect" (reprStr error)); return 2
      | .ok report => printJson report; return 0
  | "--lifecycle" :: driverPath :: first :: rest => do
    let bytes ← IO.FS.readBinFile driverPath
    let driver ← match Contract.load bytes with
      | .error error => printJson (loadError error); return 2
      | .ok loaded => pure (LinkedLedger.Artifact.ofLoaded loaded)
    match runLifecycle driver (first :: rest) with
    | .error input => printJson (errorJson "invalidLifecycleRequest" input); return 2
    | .ok output => printJson output; return 0
  | "--lifecycle" :: _ => do
    IO.eprintln "usage: soroban-vm --lifecycle <driver.wasm> <operation>@<args> ..."
    return 2
  | "--delegated-auth" :: checkerPath :: spec :: specs => do
    let bytes ← IO.FS.readBinFile checkerPath
    let checker ← match Contract.load bytes with
      | .error error => printJson (loadError error); return 2
      | .ok loaded => pure (LinkedLedger.Artifact.ofLoaded loaded)
    match runDelegatedAuth checker (spec :: specs) with
    | .ok output => printJson output; return 0
    | .error input => printJson (errorJson "invalidDelegatedAuthCase" input); return 2
  | "--delegated-auth" :: _ => do
    IO.eprintln "usage: soroban-vm --delegated-auth <checker.wasm> <case> ..."
    return 2
  | "--linked" :: callerPath :: calleePath :: first :: rest => do
    let (paths, seed, steps) ← match linkedOptions (first :: rest) with
      | .error error => printJson (errorJson "invalidLinkedRequest" error); return 2
      | .ok result => pure result
    if steps.isEmpty || paths.length ≥ 255 then
      printJson (errorJson "invalidLinkedRequest" "expected at least one step and at most 254 added dependencies")
      return 2
    let callerBytes ← IO.FS.readBinFile callerPath
    let caller ← match Contract.load callerBytes with
      | .error error => printJson (loadError error); return 2
      | .ok loaded => pure (LinkedLedger.Artifact.ofLoaded loaded)
    let mut dependencies := []
    for path in calleePath :: paths do
      let bytes ← IO.FS.readBinFile path
      match Contract.load bytes with
      | .error error => printJson (loadError error); return 2
      | .ok loaded => dependencies := LinkedLedger.Artifact.ofLoaded loaded :: dependencies
    match runLinked caller dependencies.reverse seed steps with
    | .error input => printJson (errorJson "invalidLinkedRequest" input); return 2
    | .ok output => printJson output; return 0
  | "--linked" :: _ => do
    IO.eprintln "usage: soroban-vm --linked <caller.wasm> <callee.wasm> [--dependency <wasm>] ... [--seed <hex>] <export>@[<grants>@]<args> ..."
    return 2
  | "--linked-sac" :: callerPath :: assetMode :: first :: rest => do
    let bytes ← IO.FS.readBinFile callerPath
    let caller ← match Contract.load bytes with
      | .error error => printJson (loadError error); return 2
      | .ok loaded => pure (LinkedLedger.Artifact.ofLoaded loaded)
    match runLinkedSac caller assetMode (first :: rest) with
    | .error input => printJson (errorJson "invalidLinkedRequest" input); return 2
    | .ok output => printJson output; return 0
  | "--linked-sac" :: _ => do
    IO.eprintln "usage: soroban-vm --linked-sac <caller.wasm> <native|credit|credit-admin|credit-trust> <export>@[<grants>@]<args> ..."
    return 2
  | "--events" :: path :: first :: rest => do
    let requests ← match (first :: rest).mapM parseEventRequest with
      | .ok requests => pure requests
      | .error input => printJson (errorJson "invalidEventRequest" input); return 2
    let bytes ← IO.FS.readBinFile path
    match Contract.load bytes with
    | .error error => printJson (loadError error); return 2
    | .ok loaded => printJson (runEvents loaded.core (wasmCodeHash bytes) requests); return 0
  | "--events" :: _ => do
    IO.eprintln "usage: soroban-vm --events <wasm> <export>:<u64>,... ..."
    return 2
  | "--executables" :: path :: first :: rest => do
    let bytes ← IO.FS.readBinFile path
    match Contract.load bytes with
    | .error error => printJson (loadError error); return 2
    | .ok loaded =>
      match runExecutables loaded.core bytes (first :: rest) with
      | .error input => printJson (errorJson "invalidExecutableRequest" input); return 2
      | .ok output => printJson output; return 0
  | "--executables" :: _ => do
    IO.eprintln "usage: soroban-vm --executables <wasm> <export>@<args> ..."
    return 2
  | "--ledger-context" :: sequence :: timestamp :: maxTtl :: network :: contract :: path :: first :: rest => do
    let (info, contractId) ← match parseContext sequence timestamp maxTtl network contract with
      | .ok context => pure context
      | .error input => printJson (errorJson "invalidLedgerContext" input); return 2
    let bytes ← IO.FS.readBinFile path
    match Contract.load bytes with
    | .error error => printJson (loadError error); return 2
    | .ok loaded =>
      match runLedgerContext loaded.core (wasmCodeHash bytes) info contractId (first :: rest) with
      | .error input => printJson (errorJson "invalidLedgerContext" input); return 2
      | .ok output => printJson output; return 0
  | "--ledger-context" :: _ => do
    IO.eprintln ledgerContextUsage
    return 2
  | "--contract-ttl" :: path :: first :: rest => do
    let steps ← match (first :: rest).mapM parseContractTtlStep with
      | .ok steps => pure steps
      | .error input => printJson (errorJson "invalidContractTtlStep" input); return 2
    let bytes ← IO.FS.readBinFile path
    match Contract.load bytes with
    | .error error => printJson (loadError error); return 2
    | .ok loaded => printJson (runContractTtl loaded.core (wasmCodeHash bytes) steps); return 0
  | "--contract-ttl" :: _ => do
    IO.eprintln contractTtlUsage
    return 2
  | "--ledger" :: path :: first :: rest => do
    let ctx := typedLedgerContext
    let requests ← match (first :: rest).mapM (parseLedgerStep ctx.contractId) with
      | .ok inputs => pure inputs
      | .error input => printJson (errorJson "invalidLedgerRequest" input); return 2
    let bytes ← IO.FS.readBinFile path
    match Contract.load bytes with
    | .error error => printJson (loadError error); return 2
    | .ok loaded =>
      let (results, _) := Transaction.run (executeLedgerStep loaded.core ctx)
        (fixtureLedger ctx (wasmCodeHash bytes)) requests
      printJson (.arr (results.map typedResultJson).toArray)
      return 0
  | "--ledger" :: _ => do
    IO.eprintln "usage: soroban-vm --ledger <wasm> <export>@<grants>@<args> ..."
    return 2
  | "--prng" :: seed :: path :: name :: values => do
    let seed ← match parsePrngSeed seed with
      | .ok seed => pure seed
      | .error input => printJson (errorJson "invalidPrngSeed" input); return 2
    let ctx := { typedLedgerContext with initialPrng := some (Protocol30Prng.setupBase seed).base }
    runTypedExport ctx path name values
  | "--prng" :: _ => do
    IO.eprintln "usage: soroban-vm --prng <seed-hex> <wasm> <export> [<type>:<value>...]"
    return 2
  | "--int256" :: path :: name :: values =>
    runTypedExport typedLedgerContext path name values
  | "--int256" :: _ => do
    IO.eprintln "usage: soroban-vm --int256 <wasm> <export> [<type>:<value>...]"
    return 2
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
    IO.eprintln "       soroban-vm --int256 <wasm> <export> [<type>:<value>...]"
    IO.eprintln "       soroban-vm --ledger <wasm> <export>@<grants>@<args> ..."
    IO.eprintln contractTtlUsage
    IO.eprintln ledgerContextUsage
    return 2
