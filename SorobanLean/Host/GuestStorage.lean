import SorobanLean.Host.GuestU64
import SorobanLean.Host.Storage
import SorobanLean.Wasm.SorobanMeta

namespace SorobanLean.Host.GuestStorage

open SorobanLean.Wasm

/-!
The single-contract U64 storage projection of the Protocol 30 guest ABI.
Each invocation starts with a fresh relative table. The persistent Lean store
contains the decoded U64 values. The caller supplies the footprint and
already-resolved ledger TTLs. This projection uses canonical U64 encodings.
Instance-frame flushing, recording or restoration of ledger entries, budget
charging, and other Val kinds are outside the model.
-/

abbrev Word := BitVec 64
abbrev Store := Storage.State Unit Word Word
abbrev Ctx := Storage.Context Unit Word

def defaultTime : Storage.LedgerTime :=
  { sequence := 0, maxLiveUntil := 6311999 }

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

def link (wasm : Module) : Except Trap Unit := do
  for imported in wasm.imports do
    match operation imported with
    | none => GuestU64.link { wasm with imports := #[imported] }
    | some op =>
      checkGate wasm op
      let some sig := wasm.types[imported.typeIndex]? | throw .badIndex
      if sig.params != Array.replicate op.arity .i64 || sig.result != some .i64 then
        throw .typeMismatch

private def update (state : State) (result : Except Storage.Error Store) :
    Except Trap (Word × State) :=
  (result.mapError errorTrap).map fun store => (Value.fromVoid, { state with store })

private def execute (ctx : Ctx) (time : Storage.LedgerTime) (state : State) :
    Op → List Wasm.Value → Except Trap (Word × State)
  | .put, [.i64 rawKey, .i64 rawValue, .i64 rawDurability] => do
    let key ← GuestU64.decode state.objects rawKey
    let value ← GuestU64.decode state.objects rawValue
    let durability ← decodeDurability rawDurability
    update state (Storage.putContractData ctx state.store durability key value)
  | .has, [.i64 rawKey, .i64 rawDurability] => do
    let key ← GuestU64.decode state.objects rawKey
    let durability ← decodeDurability rawDurability
    let present ← (Storage.hasContractData ctx state.store durability key).mapError errorTrap
    return (Value.fromBool present, state)
  | .get, [.i64 rawKey, .i64 rawDurability] => do
    let key ← GuestU64.decode state.objects rawKey
    let durability ← decodeDurability rawDurability
    let value ← (Storage.getContractData ctx state.store durability key).mapError errorTrap
    let (result, objects) ← GuestU64.encode state.objects value
    return (result, { state with objects })
  | .del, [.i64 rawKey, .i64 rawDurability] => do
    let key ← GuestU64.decode state.objects rawKey
    let durability ← decodeDurability rawDurability
    update state (Storage.delContractData ctx state.store durability key)
  | .extend, [.i64 rawKey, .i64 rawDurability, .i64 rawThreshold, .i64 rawExtendTo] => do
    let key ← GuestU64.decode state.objects rawKey
    let durability ← decodeDurability rawDurability
    let threshold ← decodeU32 rawThreshold
    let extendTo ← decodeU32 rawExtendTo
    update state (Storage.extendContractDataTtl ctx state.store time durability key threshold extendTo)
  | .extendV2, [.i64 rawKey, .i64 rawDurability, .i64 rawExtendTo, .i64 rawMin, .i64 rawMax] => do
    let key ← GuestU64.decode state.objects rawKey
    let durability ← decodeDurability rawDurability
    let extendTo ← decodeU32 rawExtendTo
    let minExtension ← decodeU32 rawMin
    let maxExtension ← decodeU32 rawMax
    update state
      (Storage.extendContractDataTtlV2 ctx state.store time durability key extendTo minExtension maxExtension)
  | _, _ => .error .typeMismatch

def invoke (ctx : Ctx) (time : Storage.LedgerTime) : VM.Host State :=
  fun imported args memory state =>
    match operation imported with
    | none =>
      let reply := GuestU64.invoke imported args memory state.objects
      { result := reply.result, memory := reply.memory, state := { state with objects := reply.state } }
    | some op =>
      match execute ctx time state op args.toList with
      | .error error => { result := .error error, memory, state }
      | .ok (result, next) => { result := .ok (some (.i64 result)), memory, state := next }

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

theorem put_wire_ok (ctx : Ctx) (time : Storage.LedgerTime) (state : State)
    (memory : Option MemoryState) (durability : Storage.Durability)
    {rawKey rawValue key value : Word} {next : Store}
    (keyDecoded : GuestU64.decode state.objects rawKey = .ok key)
    (valueDecoded : GuestU64.decode state.objects rawValue = .ok value)
    (put : Storage.putContractData ctx state.store durability key value = .ok next) :
    invoke ctx time ⟨"l", "_", 0⟩ #[.i64 rawKey, .i64 rawValue, .i64 (encodeDurability durability)] memory state =
      { result := .ok (some (.i64 Value.fromVoid)), memory, state := { state with store := next } } := by
  simp [invoke, operation, execute, keyDecoded, valueDecoded, put,
    update, Except.bind, Bind.bind, Except.map, Except.mapError] <;> rfl

theorem has_wire_ok (ctx : Ctx) (time : Storage.LedgerTime) (state : State)
    (memory : Option MemoryState) (durability : Storage.Durability)
    {rawKey key : Word} {present : Bool}
    (keyDecoded : GuestU64.decode state.objects rawKey = .ok key)
    (has : Storage.hasContractData ctx state.store durability key = .ok present) :
    invoke ctx time ⟨"l", "0", 0⟩ #[.i64 rawKey, .i64 (encodeDurability durability)] memory state =
      { result := .ok (some (.i64 (Value.fromBool present))), memory, state } := by
  simp [invoke, operation, execute, keyDecoded, has,
    Except.bind, Bind.bind, Except.mapError] <;> rfl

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
  simp [invoke, operation, execute, keyDecoded, get, encoded,
    Except.bind, Bind.bind, Except.mapError] <;> rfl

theorem del_wire_ok (ctx : Ctx) (time : Storage.LedgerTime) (state : State)
    (memory : Option MemoryState) (durability : Storage.Durability)
    {rawKey key : Word} {next : Store}
    (keyDecoded : GuestU64.decode state.objects rawKey = .ok key)
    (del : Storage.delContractData ctx state.store durability key = .ok next) :
    invoke ctx time ⟨"l", "2", 0⟩ #[.i64 rawKey, .i64 (encodeDurability durability)] memory state =
      { result := .ok (some (.i64 Value.fromVoid)), memory, state := { state with store := next } } := by
  simp [invoke, operation, execute, keyDecoded, del,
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
  simp [invoke, operation, execute, keyDecoded, extension,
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
  simp [invoke, operation, execute, keyDecoded, extension,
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
  simp [invoke, operation, execute, keyDecoded, valueDecoded, put,
    update, Except.bind, Bind.bind, Except.map, Except.mapError] <;> rfl

theorem get_wire_error (ctx : Ctx) (time : Storage.LedgerTime) (state : State)
    (memory : Option MemoryState) (durability : Storage.Durability)
    {rawKey key : Word} {error : Storage.Error}
    (keyDecoded : GuestU64.decode state.objects rawKey = .ok key)
    (get : Storage.getContractData ctx state.store durability key = .error error) :
    invoke ctx time ⟨"l", "1", 0⟩ #[.i64 rawKey, .i64 (encodeDurability durability)] memory state =
      { result := .error (errorTrap error), memory, state } := by
  simp [invoke, operation, execute, keyDecoded, get, Except.bind, Bind.bind, Except.mapError] <;> rfl

end SorobanLean.Host.GuestStorage
