import SorobanLean.Host.GuestU64
import SorobanLean.Host.Storage
import SorobanLean.Wasm.SorobanMeta

namespace SorobanLean.Host.GuestStorage

open SorobanLean.Wasm

/-!
The storage projection of the Protocol 30 guest ABI is generic over contract
identity, decoded keys and values, and the object table. A caller supplies
the codecs, footprint, and already-resolved ledger TTLs. The standalone U64 runner uses
canonical U64 encodings and starts each invocation with a fresh relative table.
`invoke` and `invokeStorage` return memory and a wire frame (`store`, `objects`,
and, on the typed frame, `inadmissibleInstanceKeys`). The following effects
belong to host functions and are not fields of that frame:

* Instance flush is `Host::persist_instance_storage`. On frame pop it writes a
  modified instance map into the contract-instance ledger entry through
  `Host::store_contract_instance`.
* Recording mode is `Footprint::record_access`, called from
  `Storage::put_opt_helper` and `Storage::prepare_read_only_access` in
  `FootprintMode::Recording`.
* Restoration of an expired entry is `Storage::handle_maybe_expired_entry`.
* Budget charges are `Budget::charge` from `MeteredOrdMap` (`charge_access`,
  `charge_scan`, `charge_binsearch`) through `Host::budget_ref` on
  `Storage::put`, `get`, `has`, `del`, `extend_ttl`, and `extend_ttl_v2`.
  `Host::charge_budget` is that same charge.
-/

abbrev Word := BitVec 64
abbrev Store := Storage.State Unit Word Word
abbrev Ctx := Storage.Context Unit Word

def defaultTime : Storage.LedgerTime :=
  { sequence := 0, maxLiveUntil := 6311999 }

structure WireState (objectsType valueType : Type)
    (keyType : Type := Word) (contractType : Type := Unit) where
  store : Storage.State contractType keyType valueType
  objects : objectsType
  /-- Instance keys that remain in the frame but cannot be serialized at commit. -/
  inadmissibleInstanceKeys : List keyType := []

structure State where
  store : Store
  objects : GuestU64.Table := #[]

private def invalidValue : Trap := .hostError 8 2

def encodeDurability : Storage.Durability → Word
  | .temporary => 0
  | .persistent => 1
  | .instance => 2

def decodeDurability (word : Word) : Except Trap Storage.Durability :=
  match word.toNat with
  | 0 => .ok .temporary
  | 1 => .ok .persistent
  | 2 => .ok .instance
  | _ => .error invalidValue

@[simp] theorem decode_durability (d : Storage.Durability) :
    decodeDurability (encodeDurability d) = .ok d := by
  cases d <;> rfl

def decodeU32 (word : Word) : Except Trap UInt32 :=
  match Value.tryU32 word with
  | none => .error invalidValue
  | some bits =>
    if Value.minor word = 0 then .ok ⟨bits⟩ else .error invalidValue

@[simp] theorem decode_u32 (value : UInt32) :
    decodeU32 (Value.fromU32 value.toBitVec) = .ok value := by
  simp [decodeU32, Value.fromU32, Value.tryU32]

def errorTrap : Storage.Error → Trap
  | .missingValue => .hostError 3 3
  | .exceededLimit => .hostError 3 5
  | .invalidAction => .hostError 3 6
  | .invalidInput => .hostError 3 2
  | .storageInternalError => .hostError 3 7
  | .contextInternalError => .hostError 2 7

private inductive Op where
  | put | has | get | del | extend | extendV2

private def operation (imported : Import) : Option Op :=
  match imported.moduleName, imported.fieldName with
  | "l", "_" => some .put
  | "l", "0" => some .has
  | "l", "1" => some .get
  | "l", "2" => some .del
  | "l", "7" => some .extend
  | "l", "f" => some .extendV2
  | _, _ => none

private def Op.arity : Op → Nat
  | .put => 3
  | .has | .get | .del => 2
  | .extend => 4
  | .extendV2 => 5

private def checkGate (wasm : Module) : Op → Except Trap Unit
  | .extendV2 => do
    let version ← (SorobanMeta.check wasm).mapError fun error =>
      .hostError error.scError.1 error.scError.2
    if version.protocol < 26 then throw (.hostError 1 6)
  | _ => .ok ()

def arity (imported : Import) : Option Nat := (operation imported).map Op.arity

private def linkOperation (wasm : Module) (imported : Import) (op : Op) : Except Trap Unit := do
  checkGate wasm op
  let some sig := wasm.types[imported.typeIndex]? | throw .badIndex
  if sig.params != Array.replicate op.arity .i64 || sig.result != some .i64 then
    throw .typeMismatch

def linkImport (wasm : Module) (imported : Import) : Except Trap Unit := do
  let some op := operation imported | throw .unsupportedImport
  linkOperation wasm imported op

def link (wasm : Module) : Except Trap Unit := do
  for imported in wasm.imports do
    match operation imported with
    | none => GuestU64.link { wasm with imports := #[imported] }
    | some op => linkOperation wasm imported op

variable {objectsType valueType keyType contractType : Type}
variable [DecidableEq keyType] [DecidableEq contractType]

private def update (state : WireState objectsType valueType keyType contractType)
    (result : Except Storage.Error (Storage.State contractType keyType valueType)) :
    Except Trap (Word × WireState objectsType valueType keyType contractType) :=
  (result.mapError errorTrap).map fun store => (Value.fromVoid, { state with store })

private def validateLedgerKey (admissibleKey : keyType → Bool)
    (durability : Storage.Durability) (key : keyType) : Except Trap Unit :=
  if durability = .instance || admissibleKey key then .ok ()
  else .error (errorTrap .invalidInput)

structure Validation (keyType valueType : Type) where
  put : Storage.Durability → keyType → valueType → Except Trap Unit := fun _ _ _ => .ok ()
  del : Storage.Durability → keyType → Except Trap Unit := fun _ _ => .ok ()

private def execute (ctx : Storage.Context contractType keyType) (time : Storage.LedgerTime)
    (decodeKey : objectsType → Word → Except Trap keyType)
    (decodeValue : objectsType → Word → Except Trap valueType)
    (encodeValue : objectsType → Storage.Durability → valueType → Except Trap (Word × objectsType))
    (admissibleKey : keyType → Bool)
    (validation : Validation keyType valueType)
    (state : WireState objectsType valueType keyType contractType) :
    Op → List Wasm.Value → Except Trap (Word × WireState objectsType valueType keyType contractType)
  | .put, [.i64 rawKey, .i64 rawValue, .i64 rawDurability] => do
    let key ← decodeKey state.objects rawKey
    let value ← decodeValue state.objects rawValue
    let durability ← decodeDurability rawDurability
    validation.put durability key value
    validateLedgerKey admissibleKey durability key
    let state :=
      if durability = .instance && !admissibleKey key && key ∉ state.inadmissibleInstanceKeys then
        { state with inadmissibleInstanceKeys := key :: state.inadmissibleInstanceKeys }
      else state
    update state (Storage.putContractData ctx state.store durability key value)
  | .has, [.i64 rawKey, .i64 rawDurability] => do
    let key ← decodeKey state.objects rawKey
    let durability ← decodeDurability rawDurability
    validateLedgerKey admissibleKey durability key
    let present ← (Storage.hasContractData ctx state.store durability key).mapError errorTrap
    return (Value.fromBool present, state)
  | .get, [.i64 rawKey, .i64 rawDurability] => do
    let key ← decodeKey state.objects rawKey
    let durability ← decodeDurability rawDurability
    validateLedgerKey admissibleKey durability key
    let value ← (Storage.getContractData ctx state.store durability key).mapError errorTrap
    let (result, objects) ← encodeValue state.objects durability value
    return (result, { state with objects })
  | .del, [.i64 rawKey, .i64 rawDurability] => do
    let key ← decodeKey state.objects rawKey
    let durability ← decodeDurability rawDurability
    validation.del durability key
    validateLedgerKey admissibleKey durability key
    let state :=
      if durability = .instance && !admissibleKey key then
        { state with inadmissibleInstanceKeys :=
            state.inadmissibleInstanceKeys.filter (fun other => decide (other ≠ key)) }
      else state
    update state (Storage.delContractData ctx state.store durability key)
  | .extend, [.i64 rawKey, .i64 rawDurability, .i64 rawThreshold, .i64 rawExtendTo] => do
    let key ← decodeKey state.objects rawKey
    let durability ← decodeDurability rawDurability
    let threshold ← decodeU32 rawThreshold
    let extendTo ← decodeU32 rawExtendTo
    validateLedgerKey admissibleKey durability key
    update state (Storage.extendContractDataTtl ctx state.store time durability key threshold extendTo)
  | .extendV2, [.i64 rawKey, .i64 rawDurability, .i64 rawExtendTo, .i64 rawMin, .i64 rawMax] => do
    let key ← decodeKey state.objects rawKey
    let durability ← decodeDurability rawDurability
    let extendTo ← decodeU32 rawExtendTo
    let minExtension ← decodeU32 rawMin
    let maxExtension ← decodeU32 rawMax
    validateLedgerKey admissibleKey durability key
    update state
      (Storage.extendContractDataTtlV2 ctx state.store time durability key extendTo minExtension maxExtension)
  | _, _ => .error .typeMismatch

private def invokeOperation (ctx : Storage.Context contractType keyType) (time : Storage.LedgerTime)
    (decodeKey : objectsType → Word → Except Trap keyType)
    (decodeValue : objectsType → Word → Except Trap valueType)
    (encodeValue : objectsType → Storage.Durability → valueType → Except Trap (Word × objectsType))
    (admissibleKey : keyType → Bool)
    (validation : Validation keyType valueType)
    (op : Op) (args : Array Wasm.Value) (memory : Option MemoryState)
    (state : WireState objectsType valueType keyType contractType) : VM.HostReply (WireState objectsType valueType keyType contractType) :=
  match execute ctx time decodeKey decodeValue encodeValue admissibleKey validation state op args.toList with
  | .error error => { result := .error error, memory, state }
  | .ok (result, next) => { result := .ok (some (.i64 result)), memory, state := next }

def invokeStorageValidated (ctx : Storage.Context contractType keyType) (time : Storage.LedgerTime)
    (decodeKey : objectsType → Word → Except Trap keyType)
    (decodeValue : objectsType → Word → Except Trap valueType)
    (encodeValue : objectsType → Storage.Durability → valueType → Except Trap (Word × objectsType))
    (admissibleKey : keyType → Bool) (validation : Validation keyType valueType) :
    VM.Host (WireState objectsType valueType keyType contractType) :=
  fun imported args memory state =>
    match operation imported with
    | none => { result := .error .unsupportedImport, memory, state }
    | some op => invokeOperation ctx time decodeKey decodeValue encodeValue admissibleKey validation op args memory state

def invokeStorageWithDurability (ctx : Storage.Context contractType keyType) (time : Storage.LedgerTime)
    (decodeKey : objectsType → Word → Except Trap keyType)
    (decodeValue : objectsType → Word → Except Trap valueType)
    (encodeValue : objectsType → Storage.Durability → valueType → Except Trap (Word × objectsType))
    (admissibleKey : keyType → Bool := fun _ => true) :
    VM.Host (WireState objectsType valueType keyType contractType) :=
  invokeStorageValidated ctx time decodeKey decodeValue encodeValue admissibleKey {}

def invokeStorage (ctx : Storage.Context contractType keyType) (time : Storage.LedgerTime)
    (decodeKey : objectsType → Word → Except Trap keyType)
    (decodeValue : objectsType → Word → Except Trap valueType)
    (encodeValue : objectsType → valueType → Except Trap (Word × objectsType)) :
    VM.Host (WireState objectsType valueType keyType contractType) :=
  invokeStorageWithDurability ctx time decodeKey decodeValue (fun objects _ => encodeValue objects)

def invoke (ctx : Ctx) (time : Storage.LedgerTime) : VM.Host State :=
  fun imported args memory state =>
    match operation imported with
    | none =>
      let reply := GuestU64.invoke imported args memory state.objects
      { result := reply.result, memory := reply.memory, state := { state with objects := reply.state } }
    | some op =>
      let reply := invokeOperation ctx time GuestU64.decode GuestU64.decode (fun objects _ => GuestU64.encode objects)
        (fun _ => true) {} op args memory { store := state.store, objects := state.objects }
      { result := reply.result, memory := reply.memory, state := ⟨reply.state.store, reply.state.objects⟩ }

def runExport (wasm : Module) (ctx : Ctx) (store : Store) (name : String)
    (args : Array Word) (fuel : Nat := 10000) (time : Storage.LedgerTime := defaultTime) :
    Except Trap (Word × Store) := do
  link wasm
  let mut objects := #[]
  let mut argv := #[]
  for arg in args do
    let (wire, next) ← GuestU64.encode objects arg
    objects := next
    argv := argv.push (.i64 wire)
  let (result, next) ← VM.runExport wasm (invoke ctx time) { store, objects } name argv fuel
  let some (.i64 wire) := result | throw .typeMismatch
  return (← GuestU64.decode next.objects wire, next.store)

theorem rejected_put_keeps_state
    (ctx : Storage.Context contractType keyType) (time : Storage.LedgerTime)
    (decodeKey : objectsType → Word → Except Trap keyType)
    (decodeValue : objectsType → Word → Except Trap valueType)
    (encodeValue : objectsType → Storage.Durability → valueType → Except Trap (Word × objectsType))
    (admissibleKey : keyType → Bool) (validation : Validation keyType valueType)
    (state : WireState objectsType valueType keyType contractType) (memory : Option MemoryState)
    (durability : Storage.Durability) {rawKey rawValue : Word} {key : keyType}
    {value : valueType} {trap : Trap}
    (keyDecoded : decodeKey state.objects rawKey = .ok key)
    (valueDecoded : decodeValue state.objects rawValue = .ok value)
    (rejected : validation.put durability key value = .error trap) :
    invokeStorageValidated ctx time decodeKey decodeValue encodeValue admissibleKey validation
      ⟨"l", "_", 0⟩ #[.i64 rawKey, .i64 rawValue, .i64 (encodeDurability durability)] memory state =
      { result := .error trap, memory, state } := by
  simp [invokeStorageValidated, operation, invokeOperation, execute,
    keyDecoded, valueDecoded, rejected, Bind.bind, Except.bind]

/-- An accepted typed write replaces the store and leaves the remaining wire frame intact. -/
theorem validated_typed_put_wire_ok
    (ctx : Storage.Context contractType keyType) (time : Storage.LedgerTime)
    (decodeKey : objectsType → Word → Except Trap keyType)
    (decodeValue : objectsType → Word → Except Trap valueType)
    (encodeValue : objectsType → Storage.Durability → valueType → Except Trap (Word × objectsType))
    (admissibleKey : keyType → Bool) (validation : Validation keyType valueType)
    (state : WireState objectsType valueType keyType contractType) (memory : Option MemoryState)
    (durability : Storage.Durability) (typeIndex : Nat) {rawKey rawValue : Word} {key : keyType}
    {value : valueType} {next : Storage.State contractType keyType valueType}
    (keyDecoded : decodeKey state.objects rawKey = .ok key)
    (valueDecoded : decodeValue state.objects rawValue = .ok value)
    (validated : validation.put durability key value = .ok ())
    (admissible : admissibleKey key = true)
    (put : Storage.putContractData ctx state.store durability key value = .ok next) :
    invokeStorageValidated ctx time decodeKey decodeValue encodeValue admissibleKey validation
      ⟨"l", "_", typeIndex⟩ #[.i64 rawKey, .i64 rawValue, .i64 (encodeDurability durability)] memory state =
      { result := .ok (some (.i64 Value.fromVoid)), memory, state := { state with store := next } } := by
  simp [invokeStorageValidated, operation, invokeOperation, execute, validateLedgerKey,
    keyDecoded, valueDecoded, validated, admissible, put, update, Except.bind, Bind.bind,
    Except.map, Except.mapError] <;> rfl

theorem rejected_del_keeps_state
    (ctx : Storage.Context contractType keyType) (time : Storage.LedgerTime)
    (decodeKey : objectsType → Word → Except Trap keyType)
    (decodeValue : objectsType → Word → Except Trap valueType)
    (encodeValue : objectsType → Storage.Durability → valueType → Except Trap (Word × objectsType))
    (admissibleKey : keyType → Bool) (validation : Validation keyType valueType)
    (state : WireState objectsType valueType keyType contractType) (memory : Option MemoryState)
    (durability : Storage.Durability) {rawKey : Word} {key : keyType} {trap : Trap}
    (keyDecoded : decodeKey state.objects rawKey = .ok key)
    (rejected : validation.del durability key = .error trap) :
    invokeStorageValidated ctx time decodeKey decodeValue encodeValue admissibleKey validation
      ⟨"l", "2", 0⟩ #[.i64 rawKey, .i64 (encodeDurability durability)] memory state =
      { result := .error trap, memory, state } := by
  simp [invokeStorageValidated, operation, invokeOperation, execute,
    keyDecoded, rejected, Bind.bind, Except.bind]

theorem inadmissible_ledger_put_keeps_state
    (ctx : Storage.Context contractType keyType) (time : Storage.LedgerTime)
    (decodeKey : objectsType → Word → Except Trap keyType)
    (decodeValue : objectsType → Word → Except Trap valueType)
    (encodeValue : objectsType → Storage.Durability → valueType → Except Trap (Word × objectsType))
    (admissibleKey : keyType → Bool)
    (state : WireState objectsType valueType keyType contractType) (memory : Option MemoryState)
    (durability : Storage.Durability) (ledger : durability ≠ .instance)
    (rawKey rawValue : Word) (key : keyType) (value : valueType)
    (keyDecoded : decodeKey state.objects rawKey = .ok key)
    (valueDecoded : decodeValue state.objects rawValue = .ok value)
    (inadmissible : admissibleKey key = false) :
    invokeStorageWithDurability ctx time decodeKey decodeValue encodeValue admissibleKey ⟨"l", "_", 0⟩
      #[.i64 rawKey, .i64 rawValue, .i64 (encodeDurability durability)] memory state =
      { result := .error (errorTrap .invalidInput), memory, state } := by
  simp [invokeStorageWithDurability, invokeStorageValidated, operation, invokeOperation, execute, validateLedgerKey,
    keyDecoded, valueDecoded, ledger, inadmissible, Bind.bind, Except.bind]

theorem inadmissible_instance_put_tracks_key
    (ctx : Storage.Context contractType keyType) (time : Storage.LedgerTime)
    (decodeKey : objectsType → Word → Except Trap keyType)
    (decodeValue : objectsType → Word → Except Trap valueType)
    (encodeValue : objectsType → Storage.Durability → valueType → Except Trap (Word × objectsType))
    (admissibleKey : keyType → Bool)
    (state : WireState objectsType valueType keyType contractType) (memory : Option MemoryState)
    {rawKey rawValue : Word} {key : keyType} {value : valueType}
    (keyDecoded : decodeKey state.objects rawKey = .ok key)
    (valueDecoded : decodeValue state.objects rawValue = .ok value)
    (inadmissible : admissibleKey key = false) :
    key ∈ (invokeStorageWithDurability ctx time decodeKey decodeValue encodeValue admissibleKey
      ⟨"l", "_", 0⟩ #[.i64 rawKey, .i64 rawValue, .i64 (encodeDurability .instance)]
      memory state).state.inadmissibleInstanceKeys := by
  by_cases present : key ∈ state.inadmissibleInstanceKeys <;>
    simp [invokeStorageWithDurability, invokeStorageValidated, operation, invokeOperation, execute,
      validateLedgerKey, keyDecoded, valueDecoded, inadmissible, present, update,
      Storage.put_contract_data_spec, Storage.enforce_instance, Bind.bind, Except.bind,
      Except.map, Except.mapError]

theorem inadmissible_instance_del_clears_key
    (ctx : Storage.Context contractType keyType) (time : Storage.LedgerTime)
    (decodeKey : objectsType → Word → Except Trap keyType)
    (decodeValue : objectsType → Word → Except Trap valueType)
    (encodeValue : objectsType → Storage.Durability → valueType → Except Trap (Word × objectsType))
    (admissibleKey : keyType → Bool)
    (state : WireState objectsType valueType keyType contractType) (memory : Option MemoryState)
    {rawKey : Word} {key : keyType}
    (keyDecoded : decodeKey state.objects rawKey = .ok key)
    (inadmissible : admissibleKey key = false) :
    key ∉ (invokeStorageWithDurability ctx time decodeKey decodeValue encodeValue admissibleKey
      ⟨"l", "2", 0⟩ #[.i64 rawKey, .i64 (encodeDurability .instance)]
      memory state).state.inadmissibleInstanceKeys := by
  simp [invokeStorageWithDurability, invokeStorageValidated, operation, invokeOperation, execute,
    validateLedgerKey, keyDecoded, inadmissible, update, Storage.delContractData,
    Storage.enforce_instance, Bind.bind, Except.bind, Except.map, Except.mapError,
    Pure.pure, Except.pure]

theorem typed_put_wire_ok (ctx : Storage.Context contractType keyType) (time : Storage.LedgerTime)
    (decodeKey : objectsType → Word → Except Trap keyType)
    (decodeValue : objectsType → Word → Except Trap valueType)
    (encodeValue : objectsType → valueType → Except Trap (Word × objectsType))
    (state : WireState objectsType valueType keyType contractType) (memory : Option MemoryState)
    (durability : Storage.Durability) {rawKey rawValue : Word} {key : keyType} {value : valueType}
    {next : Storage.State contractType keyType valueType}
    (keyDecoded : decodeKey state.objects rawKey = .ok key)
    (valueDecoded : decodeValue state.objects rawValue = .ok value)
    (put : Storage.putContractData ctx state.store durability key value = .ok next) :
    invokeStorage ctx time decodeKey decodeValue encodeValue ⟨"l", "_", 0⟩
      #[.i64 rawKey, .i64 rawValue, .i64 (encodeDurability durability)] memory state =
      { result := .ok (some (.i64 Value.fromVoid)), memory, state := { state with store := next } } := by
  exact validated_typed_put_wire_ok ctx time decodeKey decodeValue (fun objects _ => encodeValue objects)
    (fun _ => true) {} state memory durability 0 keyDecoded valueDecoded rfl rfl put

/-- A successful typed write commits the decoded value to its storage slot and preserves
    the slot's prior TTL, or initializes it for a new entry. Other slots are unaffected. -/
theorem typed_put_wire_effect (ctx : Storage.Context contractType keyType) (time : Storage.LedgerTime)
    (decodeKey : objectsType → Word → Except Trap keyType)
    (decodeValue : objectsType → Word → Except Trap valueType)
    (encodeValue : objectsType → valueType → Except Trap (Word × objectsType))
    (state : WireState objectsType valueType keyType contractType) (memory : Option MemoryState)
    (durability : Storage.Durability) {rawKey rawValue : Word} {key : keyType} {value : valueType}
    {next : Storage.State contractType keyType valueType}
    (keyDecoded : decodeKey state.objects rawKey = .ok key)
    (valueDecoded : decodeValue state.objects rawValue = .ok value)
    (put : Storage.putContractData ctx state.store durability key value = .ok next) :
    let reply := invokeStorage ctx time decodeKey decodeValue encodeValue ⟨"l", "_", 0⟩
      #[.i64 rawKey, .i64 rawValue, .i64 (encodeDurability durability)] memory state
    let slot := ctx.slot durability key
    Storage.valueAt reply.state.store slot = some value ∧
      Storage.ttlAt reply.state.store slot =
        (state.store slot).elim (ctx.ttlForNewEntry durability) Storage.Entry.liveUntilLedger ∧
      ∀ other, other ≠ slot → reply.state.store other = state.store other := by
  dsimp
  rw [typed_put_wire_ok ctx time decodeKey decodeValue encodeValue state memory durability
    keyDecoded valueDecoded put]
  exact Storage.put_contract_data_effect ctx state.store next durability key value put

/-- Reads leave storage intact and encode the stored value in the active object table. -/
theorem typed_get_wire_ok (ctx : Storage.Context contractType keyType) (time : Storage.LedgerTime)
    (decodeKey : objectsType → Word → Except Trap keyType)
    (decodeValue : objectsType → Word → Except Trap valueType)
    (encodeValue : objectsType → valueType → Except Trap (Word × objectsType))
    (state : WireState objectsType valueType keyType contractType) (memory : Option MemoryState)
    (durability : Storage.Durability) {rawKey wire : Word} {key : keyType} {value : valueType}
    {objects : objectsType} (keyDecoded : decodeKey state.objects rawKey = .ok key)
    (get : Storage.getContractData ctx state.store durability key = .ok value)
    (encoded : encodeValue state.objects value = .ok (wire, objects)) :
    invokeStorage ctx time decodeKey decodeValue encodeValue ⟨"l", "1", 0⟩
      #[.i64 rawKey, .i64 (encodeDurability durability)] memory state =
      { result := .ok (some (.i64 wire)), memory, state := { state with objects } } := by
  simp [invokeStorage, invokeStorageWithDurability, invokeStorageValidated, operation, invokeOperation, execute, validateLedgerKey, keyDecoded, get, encoded,
    Except.bind, Bind.bind, Except.mapError, Pure.pure, Except.pure] <;> rfl

theorem typed_has_wire_ok (ctx : Storage.Context contractType keyType) (time : Storage.LedgerTime)
    (decodeKey : objectsType → Word → Except Trap keyType)
    (decodeValue : objectsType → Word → Except Trap valueType)
    (encodeValue : objectsType → valueType → Except Trap (Word × objectsType))
    (state : WireState objectsType valueType keyType contractType)
    (memory : Option MemoryState) (durability : Storage.Durability)
    {rawKey : Word} {key : keyType} {present : Bool}
    (keyDecoded : decodeKey state.objects rawKey = .ok key)
    (has : Storage.hasContractData ctx state.store durability key = .ok present) :
    invokeStorage ctx time decodeKey decodeValue encodeValue ⟨"l", "0", 0⟩ #[.i64 rawKey, .i64 (encodeDurability durability)] memory state =
      { result := .ok (some (.i64 (Value.fromBool present))), memory, state } := by
  simp [invokeStorage, invokeStorageWithDurability, invokeStorageValidated, operation, invokeOperation, execute, validateLedgerKey, keyDecoded, has,
    Except.bind, Bind.bind, Except.mapError, Pure.pure, Except.pure] <;> rfl

theorem typed_del_wire_ok (ctx : Storage.Context contractType keyType) (time : Storage.LedgerTime)
    (decodeKey : objectsType → Word → Except Trap keyType)
    (decodeValue : objectsType → Word → Except Trap valueType)
    (encodeValue : objectsType → valueType → Except Trap (Word × objectsType))
    (state : WireState objectsType valueType keyType contractType)
    (memory : Option MemoryState) (durability : Storage.Durability)
    {rawKey : Word} {key : keyType} {next : Storage.State contractType keyType valueType}
    (keyDecoded : decodeKey state.objects rawKey = .ok key)
    (del : Storage.delContractData ctx state.store durability key = .ok next) :
    invokeStorage ctx time decodeKey decodeValue encodeValue ⟨"l", "2", 0⟩ #[.i64 rawKey, .i64 (encodeDurability durability)] memory state =
      { result := .ok (some (.i64 Value.fromVoid)), memory, state := { state with store := next } } := by
  simp [invokeStorage, invokeStorageWithDurability, invokeStorageValidated, operation, invokeOperation, execute, validateLedgerKey, keyDecoded, del,
    update, Except.bind, Bind.bind, Except.map, Except.mapError] <;> rfl

theorem typed_extend_wire_ok (ctx : Storage.Context contractType keyType) (time : Storage.LedgerTime)
    (decodeKey : objectsType → Word → Except Trap keyType)
    (decodeValue : objectsType → Word → Except Trap valueType)
    (encodeValue : objectsType → valueType → Except Trap (Word × objectsType))
    (state : WireState objectsType valueType keyType contractType)
    (memory : Option MemoryState) (durability : Storage.Durability) (threshold extendTo : UInt32)
    {rawKey : Word} {key : keyType} {next : Storage.State contractType keyType valueType}
    (keyDecoded : decodeKey state.objects rawKey = .ok key)
    (extension : Storage.extendContractDataTtl ctx state.store time durability key threshold extendTo = .ok next) :
    invokeStorage ctx time decodeKey decodeValue encodeValue ⟨"l", "7", 0⟩ #[
      .i64 rawKey, .i64 (encodeDurability durability),
      .i64 (Value.fromU32 threshold.toBitVec), .i64 (Value.fromU32 extendTo.toBitVec)] memory state =
      { result := .ok (some (.i64 Value.fromVoid)), memory, state := { state with store := next } } := by
  simp [invokeStorage, invokeStorageWithDurability, invokeStorageValidated, operation, invokeOperation, execute, validateLedgerKey, keyDecoded, extension,
    update, Except.bind, Bind.bind, Except.map, Except.mapError] <;> rfl

theorem typed_extend_v2_wire_ok (ctx : Storage.Context contractType keyType) (time : Storage.LedgerTime)
    (decodeKey : objectsType → Word → Except Trap keyType)
    (decodeValue : objectsType → Word → Except Trap valueType)
    (encodeValue : objectsType → valueType → Except Trap (Word × objectsType))
    (state : WireState objectsType valueType keyType contractType)
    (memory : Option MemoryState) (durability : Storage.Durability)
    (extendTo minExtension maxExtension : UInt32) {rawKey : Word} {key : keyType} {next : Storage.State contractType keyType valueType}
    (keyDecoded : decodeKey state.objects rawKey = .ok key)
    (extension : Storage.extendContractDataTtlV2
      ctx state.store time durability key extendTo minExtension maxExtension = .ok next) :
    invokeStorage ctx time decodeKey decodeValue encodeValue ⟨"l", "f", 0⟩ #[
      .i64 rawKey, .i64 (encodeDurability durability), .i64 (Value.fromU32 extendTo.toBitVec),
      .i64 (Value.fromU32 minExtension.toBitVec), .i64 (Value.fromU32 maxExtension.toBitVec)] memory state =
      { result := .ok (some (.i64 Value.fromVoid)), memory, state := { state with store := next } } := by
  simp [invokeStorage, invokeStorageWithDurability, invokeStorageValidated, operation, invokeOperation, execute, validateLedgerKey, keyDecoded, extension,
    update, Except.bind, Bind.bind, Except.map, Except.mapError] <;> rfl

theorem put_wire_ok (ctx : Ctx) (time : Storage.LedgerTime) (state : State)
    (memory : Option MemoryState) (durability : Storage.Durability)
    {rawKey rawValue key value : Word} {next : Store}
    (keyDecoded : GuestU64.decode state.objects rawKey = .ok key)
    (valueDecoded : GuestU64.decode state.objects rawValue = .ok value)
    (put : Storage.putContractData ctx state.store durability key value = .ok next) :
    invoke ctx time ⟨"l", "_", 0⟩ #[.i64 rawKey, .i64 rawValue, .i64 (encodeDurability durability)] memory state =
      { result := .ok (some (.i64 Value.fromVoid)), memory, state := { state with store := next } } := by
  simp [invoke, operation, invokeOperation, execute, validateLedgerKey, keyDecoded, valueDecoded, put,
    update, Except.bind, Bind.bind, Except.map, Except.mapError] <;> rfl

theorem has_wire_ok (ctx : Ctx) (time : Storage.LedgerTime) (state : State)
    (memory : Option MemoryState) (durability : Storage.Durability)
    {rawKey key : Word} {present : Bool}
    (keyDecoded : GuestU64.decode state.objects rawKey = .ok key)
    (has : Storage.hasContractData ctx state.store durability key = .ok present) :
    invoke ctx time ⟨"l", "0", 0⟩ #[.i64 rawKey, .i64 (encodeDurability durability)] memory state =
      { result := .ok (some (.i64 (Value.fromBool present))), memory, state } := by
  simp [invoke, operation, invokeOperation, execute, validateLedgerKey, keyDecoded, has,
    Except.bind, Bind.bind, Except.mapError, Pure.pure, Except.pure] <;> rfl

theorem get_wire_ok (ctx : Ctx) (time : Storage.LedgerTime) (state : State)
    (memory : Option MemoryState) (durability : Storage.Durability)
    {rawKey key value wire : Word} {objects : GuestU64.Table}
    (keyDecoded : GuestU64.decode state.objects rawKey = .ok key)
    (get : Storage.getContractData ctx state.store durability key = .ok value)
    (encoded : GuestU64.encode state.objects value = .ok (wire, objects)) :
    invoke ctx time ⟨"l", "1", 0⟩ #[.i64 rawKey, .i64 (encodeDurability durability)] memory state =
      { result := .ok (some (.i64 wire)), memory, state := { state with objects } } ∧
      GuestU64.decode objects wire = .ok value := by
  refine ⟨?_, GuestU64.encoded_roundtrip encoded⟩
  simp [invoke, operation, invokeOperation, execute, validateLedgerKey, keyDecoded, get, encoded,
    Except.bind, Bind.bind, Except.mapError, Pure.pure, Except.pure] <;> rfl

theorem del_wire_ok (ctx : Ctx) (time : Storage.LedgerTime) (state : State)
    (memory : Option MemoryState) (durability : Storage.Durability)
    {rawKey key : Word} {next : Store}
    (keyDecoded : GuestU64.decode state.objects rawKey = .ok key)
    (del : Storage.delContractData ctx state.store durability key = .ok next) :
    invoke ctx time ⟨"l", "2", 0⟩ #[.i64 rawKey, .i64 (encodeDurability durability)] memory state =
      { result := .ok (some (.i64 Value.fromVoid)), memory, state := { state with store := next } } := by
  simp [invoke, operation, invokeOperation, execute, validateLedgerKey, keyDecoded, del,
    update, Except.bind, Bind.bind, Except.map, Except.mapError] <;> rfl

theorem extend_wire_ok (ctx : Ctx) (time : Storage.LedgerTime) (state : State)
    (memory : Option MemoryState) (durability : Storage.Durability) (threshold extendTo : UInt32)
    {rawKey key : Word} {next : Store}
    (keyDecoded : GuestU64.decode state.objects rawKey = .ok key)
    (extension : Storage.extendContractDataTtl ctx state.store time durability key threshold extendTo = .ok next) :
    invoke ctx time ⟨"l", "7", 0⟩ #[
      .i64 rawKey, .i64 (encodeDurability durability),
      .i64 (Value.fromU32 threshold.toBitVec), .i64 (Value.fromU32 extendTo.toBitVec)] memory state =
      { result := .ok (some (.i64 Value.fromVoid)), memory, state := { state with store := next } } := by
  simp [invoke, operation, invokeOperation, execute, validateLedgerKey, keyDecoded, extension,
    update, Except.bind, Bind.bind, Except.map, Except.mapError] <;> rfl

theorem extend_v2_wire_ok (ctx : Ctx) (time : Storage.LedgerTime) (state : State)
    (memory : Option MemoryState) (durability : Storage.Durability)
    (extendTo minExtension maxExtension : UInt32) {rawKey key : Word} {next : Store}
    (keyDecoded : GuestU64.decode state.objects rawKey = .ok key)
    (extension : Storage.extendContractDataTtlV2
      ctx state.store time durability key extendTo minExtension maxExtension = .ok next) :
    invoke ctx time ⟨"l", "f", 0⟩ #[
      .i64 rawKey, .i64 (encodeDurability durability), .i64 (Value.fromU32 extendTo.toBitVec),
      .i64 (Value.fromU32 minExtension.toBitVec), .i64 (Value.fromU32 maxExtension.toBitVec)] memory state =
      { result := .ok (some (.i64 Value.fromVoid)), memory, state := { state with store := next } } := by
  simp [invoke, operation, invokeOperation, execute, validateLedgerKey, keyDecoded, extension,
    update, Except.bind, Bind.bind, Except.map, Except.mapError] <;> rfl

theorem put_wire_effect (ctx : Ctx) (time : Storage.LedgerTime) (state : State)
    (memory : Option MemoryState) (durability : Storage.Durability)
    {rawKey rawValue key value : Word} {next : Store}
    (keyDecoded : GuestU64.decode state.objects rawKey = .ok key)
    (valueDecoded : GuestU64.decode state.objects rawValue = .ok value)
    (put : Storage.putContractData ctx state.store durability key value = .ok next) :
    let reply := invoke ctx time ⟨"l", "_", 0⟩
      #[.i64 rawKey, .i64 rawValue, .i64 (encodeDurability durability)] memory state
    let slot := ctx.slot durability key
    Storage.valueAt reply.state.store slot = some value ∧
      Storage.ttlAt reply.state.store slot =
        (state.store slot).elim (ctx.ttlForNewEntry durability) Storage.Entry.liveUntilLedger ∧
      ∀ other, other ≠ slot → reply.state.store other = state.store other := by
  dsimp
  rw [put_wire_ok ctx time state memory durability keyDecoded valueDecoded put]
  exact Storage.put_contract_data_effect ctx state.store next durability key value put

theorem put_wire_error (ctx : Ctx) (time : Storage.LedgerTime) (state : State)
    (memory : Option MemoryState) (durability : Storage.Durability)
    {rawKey rawValue key value : Word} {error : Storage.Error}
    (keyDecoded : GuestU64.decode state.objects rawKey = .ok key)
    (valueDecoded : GuestU64.decode state.objects rawValue = .ok value)
    (put : Storage.putContractData ctx state.store durability key value = .error error) :
    invoke ctx time ⟨"l", "_", 0⟩ #[.i64 rawKey, .i64 rawValue, .i64 (encodeDurability durability)] memory state =
      { result := .error (errorTrap error), memory, state } := by
  simp [invoke, operation, invokeOperation, execute, validateLedgerKey, keyDecoded, valueDecoded, put,
    update, Except.bind, Bind.bind, Except.map, Except.mapError] <;> rfl

theorem get_wire_error (ctx : Ctx) (time : Storage.LedgerTime) (state : State)
    (memory : Option MemoryState) (durability : Storage.Durability)
    {rawKey key : Word} {error : Storage.Error}
    (keyDecoded : GuestU64.decode state.objects rawKey = .ok key)
    (get : Storage.getContractData ctx state.store durability key = .error error) :
    invoke ctx time ⟨"l", "1", 0⟩ #[.i64 rawKey, .i64 (encodeDurability durability)] memory state =
      { result := .error (errorTrap error), memory, state } := by
  simp [invoke, operation, invokeOperation, execute, validateLedgerKey, keyDecoded, get, Except.bind, Bind.bind, Except.mapError] <;> rfl

theorem invokeStorage_preserves_memory
    (ctx : Storage.Context contractType keyType) (time : Storage.LedgerTime)
    (decodeKey : objectsType → Word → Except Trap keyType)
    (decodeValue : objectsType → Word → Except Trap valueType)
    (encodeValue : objectsType → valueType → Except Trap (Word × objectsType))
    (imported : Import) (args : Array Wasm.Value) (memory : Option MemoryState)
    (state : WireState objectsType valueType keyType contractType) :
    (invokeStorage ctx time decodeKey decodeValue encodeValue imported args memory state).memory =
      memory := by
  simp only [invokeStorage, invokeStorageWithDurability, invokeStorageValidated]
  split
  · rfl
  · simp only [invokeOperation]
    split <;> rfl

theorem invoke_preserves_memory (ctx : Ctx) (time : Storage.LedgerTime) (imported : Import)
    (args : Array Wasm.Value) (memory : Option MemoryState) (state : State) :
    (invoke ctx time imported args memory state).memory = memory := by
  unfold invoke
  split
  · unfold GuestU64.invoke
    split
    · rfl
    · split <;> rfl
    · rfl
  · unfold invokeOperation
    split <;> rfl

/-- A successful instance `l/_` write updates that instance slot only.
    `Host::persist_instance_storage` would also write the contract-instance ledger entry. -/
theorem typed_instance_put_leaves_ledger_slots
    (ctx : Storage.Context contractType keyType) (time : Storage.LedgerTime)
    (decodeKey : objectsType → Word → Except Trap keyType)
    (decodeValue : objectsType → Word → Except Trap valueType)
    (encodeValue : objectsType → valueType → Except Trap (Word × objectsType))
    (state : WireState objectsType valueType keyType contractType) (memory : Option MemoryState)
    {rawKey rawValue : Word} {key : keyType} {value : valueType}
    {next : Storage.State contractType keyType valueType}
    (keyDecoded : decodeKey state.objects rawKey = .ok key)
    (valueDecoded : decodeValue state.objects rawValue = .ok value)
    (put : Storage.putContractData ctx state.store .instance key value = .ok next) :
    let reply := invokeStorage ctx time decodeKey decodeValue encodeValue ⟨"l", "_", 0⟩
      #[.i64 rawKey, .i64 rawValue, .i64 (encodeDurability .instance)] memory state
    ∀ slot, slot.durability ≠ .instance → reply.state.store slot = state.store slot := by
  dsimp
  rw [typed_put_wire_ok ctx time decodeKey decodeValue encodeValue state memory .instance
    keyDecoded valueDecoded put]
  intro slot hdur
  exact Storage.instance_put_leaves_ledger_slots ctx state.store next key value put slot hdur

theorem instance_put_leaves_ledger_slots (ctx : Ctx) (time : Storage.LedgerTime) (state : State)
    (memory : Option MemoryState) {rawKey rawValue key value : Word} {next : Store}
    (keyDecoded : GuestU64.decode state.objects rawKey = .ok key)
    (valueDecoded : GuestU64.decode state.objects rawValue = .ok value)
    (put : Storage.putContractData ctx state.store .instance key value = .ok next) :
    let reply := invoke ctx time ⟨"l", "_", 0⟩
      #[.i64 rawKey, .i64 rawValue, .i64 (encodeDurability .instance)] memory state
    ∀ slot, slot.durability ≠ .instance → reply.state.store slot = state.store slot := by
  dsimp
  rw [put_wire_ok ctx time state memory .instance keyDecoded valueDecoded put]
  intro slot hdur
  exact Storage.instance_put_leaves_ledger_slots ctx state.store next key value put slot hdur

/-- A successful instance `l/2` delete leaves temporary and persistent slots unchanged. -/
theorem typed_instance_del_leaves_ledger_slots
    (ctx : Storage.Context contractType keyType) (time : Storage.LedgerTime)
    (decodeKey : objectsType → Word → Except Trap keyType)
    (decodeValue : objectsType → Word → Except Trap valueType)
    (encodeValue : objectsType → valueType → Except Trap (Word × objectsType))
    (state : WireState objectsType valueType keyType contractType) (memory : Option MemoryState)
    {rawKey : Word} {key : keyType} {next : Storage.State contractType keyType valueType}
    (keyDecoded : decodeKey state.objects rawKey = .ok key)
    (del : Storage.delContractData ctx state.store .instance key = .ok next) :
    let reply := invokeStorage ctx time decodeKey decodeValue encodeValue ⟨"l", "2", 0⟩
      #[.i64 rawKey, .i64 (encodeDurability .instance)] memory state
    ∀ slot, slot.durability ≠ .instance → reply.state.store slot = state.store slot := by
  dsimp
  rw [typed_del_wire_ok ctx time decodeKey decodeValue encodeValue state memory .instance
    keyDecoded del]
  intro slot hdur
  exact Storage.instance_del_leaves_ledger_slots ctx state.store next key del slot hdur

theorem instance_del_leaves_ledger_slots (ctx : Ctx) (time : Storage.LedgerTime) (state : State)
    (memory : Option MemoryState) {rawKey key : Word} {next : Store}
    (keyDecoded : GuestU64.decode state.objects rawKey = .ok key)
    (del : Storage.delContractData ctx state.store .instance key = .ok next) :
    let reply := invoke ctx time ⟨"l", "2", 0⟩
      #[.i64 rawKey, .i64 (encodeDurability .instance)] memory state
    ∀ slot, slot.durability ≠ .instance → reply.state.store slot = state.store slot := by
  dsimp
  rw [del_wire_ok ctx time state memory .instance keyDecoded del]
  intro slot hdur
  exact Storage.instance_del_leaves_ledger_slots ctx state.store next key del slot hdur

/-- Import `l/7` replaces the store with the TTL extension and leaves the stored
    value, the object table, and every other slot unchanged. -/
theorem typed_extend_wire_preserves_value
    (ctx : Storage.Context contractType keyType) (time : Storage.LedgerTime)
    (decodeKey : objectsType → Word → Except Trap keyType)
    (decodeValue : objectsType → Word → Except Trap valueType)
    (encodeValue : objectsType → valueType → Except Trap (Word × objectsType))
    (state : WireState objectsType valueType keyType contractType)
    (memory : Option MemoryState) (durability : Storage.Durability) (threshold extendTo : UInt32)
    {rawKey : Word} {key : keyType} {next : Storage.State contractType keyType valueType}
    (keyDecoded : decodeKey state.objects rawKey = .ok key)
    (extension : Storage.extendContractDataTtl ctx state.store time durability key threshold extendTo =
      .ok next) :
    let reply := invokeStorage ctx time decodeKey decodeValue encodeValue ⟨"l", "7", 0⟩ #[
      .i64 rawKey, .i64 (encodeDurability durability),
      .i64 (Value.fromU32 threshold.toBitVec), .i64 (Value.fromU32 extendTo.toBitVec)] memory state
    reply.memory = memory ∧ reply.state.objects = state.objects ∧
      reply.state.inadmissibleInstanceKeys = state.inadmissibleInstanceKeys ∧
      (∀ slot, Storage.valueAt reply.state.store slot = Storage.valueAt state.store slot) ∧
      ∀ other, other ≠ ctx.slot durability key → reply.state.store other = state.store other := by
  dsimp
  rw [typed_extend_wire_ok ctx time decodeKey decodeValue encodeValue state memory durability
    threshold extendTo keyDecoded extension]
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · exact Storage.extend_contract_data_ttl_preserves_value ctx state.store next time durability key
      threshold extendTo extension
  · intro other hne
    exact Storage.extend_contract_data_ttl_other_slot ctx state.store next time durability key
      threshold extendTo extension other hne

theorem extend_wire_preserves_value (ctx : Ctx) (time : Storage.LedgerTime) (state : State)
    (memory : Option MemoryState) (durability : Storage.Durability) (threshold extendTo : UInt32)
    {rawKey key : Word} {next : Store}
    (keyDecoded : GuestU64.decode state.objects rawKey = .ok key)
    (extension : Storage.extendContractDataTtl ctx state.store time durability key threshold extendTo =
      .ok next) :
    let reply := invoke ctx time ⟨"l", "7", 0⟩ #[
      .i64 rawKey, .i64 (encodeDurability durability),
      .i64 (Value.fromU32 threshold.toBitVec), .i64 (Value.fromU32 extendTo.toBitVec)] memory state
    reply.memory = memory ∧ reply.state.objects = state.objects ∧
      (∀ slot, Storage.valueAt reply.state.store slot = Storage.valueAt state.store slot) ∧
      ∀ other, other ≠ ctx.slot durability key → reply.state.store other = state.store other := by
  dsimp
  rw [extend_wire_ok ctx time state memory durability threshold extendTo keyDecoded extension]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · exact Storage.extend_contract_data_ttl_preserves_value ctx state.store next time durability key
      threshold extendTo extension
  · intro other hne
    exact Storage.extend_contract_data_ttl_other_slot ctx state.store next time durability key
      threshold extendTo extension other hne

/-- Import `l/f` replaces the store with the bounded TTL extension and leaves the
    stored value, the object table, and every other slot unchanged. -/
theorem typed_extend_v2_wire_preserves_value
    (ctx : Storage.Context contractType keyType) (time : Storage.LedgerTime)
    (decodeKey : objectsType → Word → Except Trap keyType)
    (decodeValue : objectsType → Word → Except Trap valueType)
    (encodeValue : objectsType → valueType → Except Trap (Word × objectsType))
    (state : WireState objectsType valueType keyType contractType)
    (memory : Option MemoryState) (durability : Storage.Durability)
    (extendTo minExtension maxExtension : UInt32) {rawKey : Word} {key : keyType}
    {next : Storage.State contractType keyType valueType}
    (keyDecoded : decodeKey state.objects rawKey = .ok key)
    (extension : Storage.extendContractDataTtlV2 ctx state.store time durability key extendTo
      minExtension maxExtension = .ok next) :
    let reply := invokeStorage ctx time decodeKey decodeValue encodeValue ⟨"l", "f", 0⟩ #[
      .i64 rawKey, .i64 (encodeDurability durability), .i64 (Value.fromU32 extendTo.toBitVec),
      .i64 (Value.fromU32 minExtension.toBitVec), .i64 (Value.fromU32 maxExtension.toBitVec)]
      memory state
    reply.memory = memory ∧ reply.state.objects = state.objects ∧
      reply.state.inadmissibleInstanceKeys = state.inadmissibleInstanceKeys ∧
      (∀ slot, Storage.valueAt reply.state.store slot = Storage.valueAt state.store slot) ∧
      ∀ other, other ≠ ctx.slot durability key → reply.state.store other = state.store other := by
  dsimp
  rw [typed_extend_v2_wire_ok ctx time decodeKey decodeValue encodeValue state memory durability
    extendTo minExtension maxExtension keyDecoded extension]
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · exact Storage.extend_contract_data_ttl_v2_preserves_value ctx state.store next time durability key
      extendTo minExtension maxExtension extension
  · intro other hne
    exact Storage.extend_contract_data_ttl_v2_other_slot ctx state.store next time durability key
      extendTo minExtension maxExtension extension other hne

theorem extend_v2_wire_preserves_value (ctx : Ctx) (time : Storage.LedgerTime) (state : State)
    (memory : Option MemoryState) (durability : Storage.Durability)
    (extendTo minExtension maxExtension : UInt32) {rawKey key : Word} {next : Store}
    (keyDecoded : GuestU64.decode state.objects rawKey = .ok key)
    (extension : Storage.extendContractDataTtlV2 ctx state.store time durability key extendTo
      minExtension maxExtension = .ok next) :
    let reply := invoke ctx time ⟨"l", "f", 0⟩ #[
      .i64 rawKey, .i64 (encodeDurability durability), .i64 (Value.fromU32 extendTo.toBitVec),
      .i64 (Value.fromU32 minExtension.toBitVec), .i64 (Value.fromU32 maxExtension.toBitVec)]
      memory state
    reply.memory = memory ∧ reply.state.objects = state.objects ∧
      (∀ slot, Storage.valueAt reply.state.store slot = Storage.valueAt state.store slot) ∧
      ∀ other, other ≠ ctx.slot durability key → reply.state.store other = state.store other := by
  dsimp
  rw [extend_v2_wire_ok ctx time state memory durability extendTo minExtension maxExtension
    keyDecoded extension]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · exact Storage.extend_contract_data_ttl_v2_preserves_value ctx state.store next time durability key
      extendTo minExtension maxExtension extension
  · intro other hne
    exact Storage.extend_contract_data_ttl_v2_other_slot ctx state.store next time durability key
      extendTo minExtension maxExtension extension other hne

private theorem bind_ok {α σ : Type} {mx : Except Trap α}
    {f : α → Except Trap (Word × σ)} {word : Word} {next : σ}
    (h : Bind.bind mx f = .ok (word, next)) :
    ∃ x, mx = .ok x ∧ f x = .ok (word, next) := by
  cases mx with
  | error _ => simp [Bind.bind, Except.bind] at h
  | ok x =>
    refine ⟨x, rfl, ?_⟩
    simpa [Bind.bind, Except.bind] using h

private theorem execute_has_keeps_state
    (ctx : Storage.Context contractType keyType) (time : Storage.LedgerTime)
    (decodeKey : objectsType → Word → Except Trap keyType)
    (decodeValue : objectsType → Word → Except Trap valueType)
    (encodeValue : objectsType → Storage.Durability → valueType → Except Trap (Word × objectsType))
    (admissibleKey : keyType → Bool) (validation : Validation keyType valueType)
    (state : WireState objectsType valueType keyType contractType)
    (args : List Wasm.Value) {word : Word}
    {next : WireState objectsType valueType keyType contractType}
    (executed : execute ctx time decodeKey decodeValue encodeValue admissibleKey validation state
      .has args = .ok (word, next)) :
    next = state := by
  cases args with
  | nil => simp [execute] at executed
  | cons head tail =>
    cases head with
    | i32 _ => simp [execute] at executed
    | i64 rawKey =>
      cases tail with
      | nil => simp [execute] at executed
      | cons second rest =>
        cases second with
        | i32 _ => simp [execute] at executed
        | i64 rawDurability =>
          cases rest with
          | cons _ _ => simp [execute] at executed
          | nil =>
            simp only [execute] at executed
            obtain ⟨key, _, executed⟩ := bind_ok executed
            obtain ⟨durability, _, executed⟩ := bind_ok executed
            obtain ⟨_, _, executed⟩ := bind_ok executed
            generalize hmx :
              Except.mapError errorTrap (Storage.hasContractData ctx state.store durability key) = mx
              at executed
            clear hmx
            cases mx with
            | error _ => simp [Functor.map, Except.map] at executed
            | ok _ =>
              simp [Functor.map, Except.map] at executed
              rcases executed with ⟨rfl, rfl⟩
              rfl

/-- Import `l/0` leaves memory and the wire frame unchanged for every argument list. -/
theorem typed_has_import_preserves_frame
    (ctx : Storage.Context contractType keyType) (time : Storage.LedgerTime)
    (decodeKey : objectsType → Word → Except Trap keyType)
    (decodeValue : objectsType → Word → Except Trap valueType)
    (encodeValue : objectsType → valueType → Except Trap (Word × objectsType))
    (state : WireState objectsType valueType keyType contractType)
    (memory : Option MemoryState) (args : Array Wasm.Value) :
    let reply := invokeStorage ctx time decodeKey decodeValue encodeValue ⟨"l", "0", 0⟩ args memory state
    reply.memory = memory ∧ reply.state = state := by
  dsimp [invokeStorage, invokeStorageWithDurability, invokeStorageValidated, operation, invokeOperation]
  cases executed : execute ctx time decodeKey decodeValue (fun objects _ => encodeValue objects)
      (fun _ => true) {} state .has args.toList with
  | error _ => simp [executed]
  | ok result =>
    rcases result with ⟨word, next⟩
    have hnext := execute_has_keeps_state ctx time decodeKey decodeValue
      (fun objects _ => encodeValue objects) (fun _ => true) {} state args.toList executed
    simp [executed, hnext]

omit [DecidableEq keyType] [DecidableEq contractType] in
private theorem update_frame
    {frame : WireState objectsType valueType keyType contractType}
    {result : Except Storage.Error (Storage.State contractType keyType valueType)}
    {word : Word} {next : WireState objectsType valueType keyType contractType}
    (h : update frame result = .ok (word, next)) :
    ∃ store, result = .ok store ∧ next = { frame with store } := by
  cases result with
  | error _ => simp [update, Except.map, Except.mapError] at h
  | ok store =>
    simp [update, Except.map, Except.mapError] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨store, rfl, rfl⟩

private theorem execute_get_preserves_store
    (ctx : Storage.Context contractType keyType) (time : Storage.LedgerTime)
    (decodeKey : objectsType → Word → Except Trap keyType)
    (decodeValue : objectsType → Word → Except Trap valueType)
    (encodeValue : objectsType → Storage.Durability → valueType → Except Trap (Word × objectsType))
    (admissibleKey : keyType → Bool) (validation : Validation keyType valueType)
    (state : WireState objectsType valueType keyType contractType)
    (args : List Wasm.Value) {word : Word}
    {next : WireState objectsType valueType keyType contractType}
    (executed : execute ctx time decodeKey decodeValue encodeValue admissibleKey validation state
      .get args = .ok (word, next)) :
    next.store = state.store ∧ next.inadmissibleInstanceKeys = state.inadmissibleInstanceKeys := by
  cases args with
  | nil => simp [execute] at executed
  | cons head tail =>
    cases head with
    | i32 _ => simp [execute] at executed
    | i64 _ =>
      cases tail with
      | nil => simp [execute] at executed
      | cons second rest =>
        cases second with
        | i32 _ => simp [execute] at executed
        | i64 _ =>
          cases rest with
          | cons _ _ => simp [execute] at executed
          | nil =>
            simp only [execute] at executed
            obtain ⟨_, _, executed⟩ := bind_ok executed
            obtain ⟨_, _, executed⟩ := bind_ok executed
            obtain ⟨_, _, executed⟩ := bind_ok executed
            obtain ⟨_, _, executed⟩ := bind_ok executed
            obtain ⟨encoded, _, executed⟩ := bind_ok executed
            cases encoded with
            | mk _ _ =>
              simp [Pure.pure, Except.pure] at executed
              rcases executed with ⟨rfl, rfl⟩
              exact ⟨rfl, rfl⟩

private theorem execute_put_preserves_objects
    (ctx : Storage.Context contractType keyType) (time : Storage.LedgerTime)
    (decodeKey : objectsType → Word → Except Trap keyType)
    (decodeValue : objectsType → Word → Except Trap valueType)
    (encodeValue : objectsType → Storage.Durability → valueType → Except Trap (Word × objectsType))
    (admissibleKey : keyType → Bool) (validation : Validation keyType valueType)
    (state : WireState objectsType valueType keyType contractType)
    (args : List Wasm.Value) {word : Word}
    {next : WireState objectsType valueType keyType contractType}
    (executed : execute ctx time decodeKey decodeValue encodeValue admissibleKey validation state
      .put args = .ok (word, next)) :
    next.objects = state.objects := by
  cases args with
  | nil => simp [execute] at executed
  | cons head tail =>
    cases head with
    | i32 _ => simp [execute] at executed
    | i64 _ =>
      cases tail with
      | nil => simp [execute] at executed
      | cons second rest =>
        cases second with
        | i32 _ => simp [execute] at executed
        | i64 _ =>
          cases rest with
          | nil => simp [execute] at executed
          | cons third more =>
            cases third with
            | i32 _ => simp [execute] at executed
            | i64 _ =>
              cases more with
              | cons _ _ => simp [execute] at executed
              | nil =>
                simp only [execute] at executed
                obtain ⟨_, _, executed⟩ := bind_ok executed
                obtain ⟨_, _, executed⟩ := bind_ok executed
                obtain ⟨_, _, executed⟩ := bind_ok executed
                obtain ⟨_, _, executed⟩ := bind_ok executed
                obtain ⟨_, _, executed⟩ := bind_ok executed
                split at executed <;>
                  (obtain ⟨_, _, hnext⟩ := update_frame executed
                   cases hnext
                   rfl)

private theorem execute_del_preserves_objects
    (ctx : Storage.Context contractType keyType) (time : Storage.LedgerTime)
    (decodeKey : objectsType → Word → Except Trap keyType)
    (decodeValue : objectsType → Word → Except Trap valueType)
    (encodeValue : objectsType → Storage.Durability → valueType → Except Trap (Word × objectsType))
    (admissibleKey : keyType → Bool) (validation : Validation keyType valueType)
    (state : WireState objectsType valueType keyType contractType)
    (args : List Wasm.Value) {word : Word}
    {next : WireState objectsType valueType keyType contractType}
    (executed : execute ctx time decodeKey decodeValue encodeValue admissibleKey validation state
      .del args = .ok (word, next)) :
    next.objects = state.objects := by
  cases args with
  | nil => simp [execute] at executed
  | cons head tail =>
    cases head with
    | i32 _ => simp [execute] at executed
    | i64 _ =>
      cases tail with
      | nil => simp [execute] at executed
      | cons second rest =>
        cases second with
        | i32 _ => simp [execute] at executed
        | i64 _ =>
          cases rest with
          | cons _ _ => simp [execute] at executed
          | nil =>
            simp only [execute] at executed
            obtain ⟨_, _, executed⟩ := bind_ok executed
            obtain ⟨_, _, executed⟩ := bind_ok executed
            obtain ⟨_, _, executed⟩ := bind_ok executed
            obtain ⟨_, _, executed⟩ := bind_ok executed
            split at executed <;>
              (obtain ⟨_, _, hnext⟩ := update_frame executed
               cases hnext
               rfl)

/-- Import `l/1` leaves memory, the store, and the inadmissible-instance list unchanged. -/
theorem typed_get_import_preserves_store
    (ctx : Storage.Context contractType keyType) (time : Storage.LedgerTime)
    (decodeKey : objectsType → Word → Except Trap keyType)
    (decodeValue : objectsType → Word → Except Trap valueType)
    (encodeValue : objectsType → valueType → Except Trap (Word × objectsType))
    (state : WireState objectsType valueType keyType contractType)
    (memory : Option MemoryState) (args : Array Wasm.Value) :
    let reply := invokeStorage ctx time decodeKey decodeValue encodeValue ⟨"l", "1", 0⟩ args memory state
    reply.memory = memory ∧ reply.state.store = state.store ∧
      reply.state.inadmissibleInstanceKeys = state.inadmissibleInstanceKeys := by
  dsimp [invokeStorage, invokeStorageWithDurability, invokeStorageValidated, operation, invokeOperation]
  cases executed : execute ctx time decodeKey decodeValue (fun objects _ => encodeValue objects)
      (fun _ => true) {} state .get args.toList with
  | error _ => simp [executed]
  | ok result =>
    rcases result with ⟨_, next⟩
    have hnext := execute_get_preserves_store ctx time decodeKey decodeValue
      (fun objects _ => encodeValue objects) (fun _ => true) {} state args.toList executed
    simp [executed, hnext]

/-- Import `l/_` leaves memory and the object table unchanged. -/
theorem typed_put_import_preserves_objects
    (ctx : Storage.Context contractType keyType) (time : Storage.LedgerTime)
    (decodeKey : objectsType → Word → Except Trap keyType)
    (decodeValue : objectsType → Word → Except Trap valueType)
    (encodeValue : objectsType → valueType → Except Trap (Word × objectsType))
    (state : WireState objectsType valueType keyType contractType)
    (memory : Option MemoryState) (args : Array Wasm.Value) :
    let reply := invokeStorage ctx time decodeKey decodeValue encodeValue ⟨"l", "_", 0⟩ args memory state
    reply.memory = memory ∧ reply.state.objects = state.objects := by
  dsimp [invokeStorage, invokeStorageWithDurability, invokeStorageValidated, operation, invokeOperation]
  cases executed : execute ctx time decodeKey decodeValue (fun objects _ => encodeValue objects)
      (fun _ => true) {} state .put args.toList with
  | error _ => simp [executed]
  | ok result =>
    rcases result with ⟨_, next⟩
    have hnext := execute_put_preserves_objects ctx time decodeKey decodeValue
      (fun objects _ => encodeValue objects) (fun _ => true) {} state args.toList executed
    simp [executed, hnext]

/-- Import `l/2` leaves memory and the object table unchanged. -/
theorem typed_del_import_preserves_objects
    (ctx : Storage.Context contractType keyType) (time : Storage.LedgerTime)
    (decodeKey : objectsType → Word → Except Trap keyType)
    (decodeValue : objectsType → Word → Except Trap valueType)
    (encodeValue : objectsType → valueType → Except Trap (Word × objectsType))
    (state : WireState objectsType valueType keyType contractType)
    (memory : Option MemoryState) (args : Array Wasm.Value) :
    let reply := invokeStorage ctx time decodeKey decodeValue encodeValue ⟨"l", "2", 0⟩ args memory state
    reply.memory = memory ∧ reply.state.objects = state.objects := by
  dsimp [invokeStorage, invokeStorageWithDurability, invokeStorageValidated, operation, invokeOperation]
  cases executed : execute ctx time decodeKey decodeValue (fun objects _ => encodeValue objects)
      (fun _ => true) {} state .del args.toList with
  | error _ => simp [executed]
  | ok result =>
    rcases result with ⟨_, next⟩
    have hnext := execute_del_preserves_objects ctx time decodeKey decodeValue
      (fun objects _ => encodeValue objects) (fun _ => true) {} state args.toList executed
    simp [executed, hnext]

end SorobanLean.Host.GuestStorage
