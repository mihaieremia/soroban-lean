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
The model leaves instance-frame flushing, ledger recording and restoration,
and budget charging to the surrounding host.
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

end SorobanLean.Host.GuestStorage
