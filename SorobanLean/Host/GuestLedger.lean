import SorobanLean.Host.DelegatedAccountAuth
import SorobanLean.Host.GuestAuth
import SorobanLean.Host.SignedAuthorization
import SorobanLean.Host.GuestBls12381
import SorobanLean.Host.GuestBn254
import SorobanLean.Host.GuestContext
import SorobanLean.Host.GuestContractId
import SorobanLean.Host.GuestContractTtl
import SorobanLean.Host.GuestEcdsa
import SorobanLean.Host.GuestEd25519
import SorobanLean.Host.GuestEvents
import SorobanLean.Host.GuestExecutable
import SorobanLean.Host.GuestExecutableStorage
import SorobanLean.Host.GuestExecutableUpdate
import SorobanLean.Host.GuestHash
import SorobanLean.Host.GuestMap
import SorobanLean.Host.GuestMlDsa
import SorobanLean.Host.GuestPoseidon
import SorobanLean.Host.GuestPrng
import SorobanLean.Host.GuestScalarField
import SorobanLean.Host.GuestStrKey
import SorobanLean.Host.GuestSymbol
import SorobanLean.Host.GuestXdr
import SorobanLean.Host.SacClassic
import SorobanLean.Host.Transaction

namespace SorobanLean.Host.GuestLedger

open SorobanLean.Wasm

abbrev Word := GuestObjects.Word
abbrev Store := Storage.State Auth.ContractId RuntimeVal RuntimeVal
abbrev StorageContext := Storage.Context Auth.ContractId RuntimeVal
abbrev FrameStore := Storage.State Auth.ContractId RuntimeVal GuestObjects.VectorEntry

def startStorageFrame (store : Store) : FrameStore :=
  fun slot => (store slot).map fun entry => ⟨⟨entry.value, none⟩, entry.liveUntilLedger⟩

def commitStorageFrame (store : FrameStore) : Store :=
  fun slot => (store slot).map fun entry => ⟨entry.value.value, entry.liveUntilLedger⟩

theorem commit_untouched_storage (store : Store) :
    commitStorageFrame (startStorageFrame store) = store := by
  funext slot
  unfold commitStorageFrame startStorageFrame
  cases store slot <;> rfl

def returnStoredValue (objects : GuestObjects.Table) (durability : Storage.Durability)
    (entry : GuestObjects.VectorEntry) : Except Trap (Word × GuestObjects.Table) :=
  if durability = .instance then GuestVector.returnEntry objects entry
  else GuestInt256.encode objects entry.value

theorem return_instance_value (objects : GuestObjects.Table) (entry : GuestObjects.VectorEntry) :
    returnStoredValue objects .instance entry = GuestVector.returnEntry objects entry := by
  simp [returnStoredValue]

theorem return_ledger_value (objects : GuestObjects.Table) (entry : GuestObjects.VectorEntry)
    (durability : Storage.Durability) (ledger : durability ≠ .instance) :
    returnStoredValue objects durability entry = GuestInt256.encode objects entry.value := by
  simp [returnStoredValue, ledger]

theorem reopened_storage_has_no_guest_reference (store : FrameStore)
    (slot : Storage.Slot Auth.ContractId RuntimeVal) :
    (startStorageFrame (commitStorageFrame store) slot).map (fun entry => entry.value.source) =
      (store slot).map (fun _ => none) := by
  unfold startStorageFrame commitStorageFrame
  cases store slot <;> rfl

structure LedgerState where
  store : Store
  contractTtl : ContractTtl.State := fun _ => none
  classic : SacClassic.State := {}

structure Context where
  storage : StorageContext
  time : Storage.LedgerTime := GuestStorage.defaultTime
  source : SourceAccountAuth.Account
  ttlContext : ContractTtl.Context := {
    currentContract := ()
    footprint := fun _ => none
    temporaryMinLiveUntil := 0
    persistentMinLiveUntil := 0
  }
  /-- Ledger metadata for getters. Supply storage time and TTL bounds from the same ledger. -/
  ledgerInfo : Option LedgerContext.Info := none
  /-- Base stream supplied by the embedder for each top-level invocation. -/
  initialPrng : Option ChaCha20.Rng := none
  executableAccounts : AddressExecutable.Accounts := fun _ => .ok false
  classic : Option SacClassic.Context := none
  signedAuthorization : Option SignedAuthorization.Context := none

def Context.contractId (ctx : Context) : Auth.ContractId := ctx.storage.currentContract

structure State where
  store : FrameStore
  auth : SourceAccountAuth.State
  objects : GuestObjects.Table
  contractTtl : ContractTtl.State
  events : GuestEvents.Buffer
  prngBase : Option ChaCha20.Rng
  prngFrame : Option ChaCha20.Rng
  inadmissibleInstanceKeys : List RuntimeVal := []
  classic : SacClassic.State := {}
  delegatedAuth : DelegatedAccountAuth.Stack := []
  signedAuthorization : Option (SignedAuthorization.State Unit) := none

structure Invocation where
  value : RuntimeVal
  events : GuestEvents.Buffer

structure Request where
  functionName : String
  args : List RuntimeVal
  grants : List (Auth.Tree RuntimeVal)

inductive ImportGroup where
  | storage
  | integer
  | authorization
  | context
  | vector
  | map
  | symbol
  | contractTtl
  | failure
  | xdr
  | events
  | strkey
  | prng
  | hash
  | ecdsa
  | poseidon
  | bls12381
  | bn254
  | mlDsa
  | ed25519
  | contractId
  | executable
  | executableUpdate
  | scalarField
  deriving DecidableEq

def route (imported : Import) : Option ImportGroup :=
  if (GuestStorage.arity imported).isSome then some .storage
  else if GuestContractTtl.supports imported then some .contractTtl
  else if GuestXdr.supports imported then some .xdr
  else if GuestStrKey.supports imported then some .strkey
  else if GuestPrng.supports imported then some .prng
  else if GuestHash.supports imported then some .hash
  else if GuestEcdsa.supports imported then some .ecdsa
  else if GuestPoseidon.supports imported then some .poseidon
  else if GuestBls12381.supports imported then some .bls12381
  else if GuestBn254.supports imported then some .bn254
  else if GuestMlDsa.supports imported then some .mlDsa
  else if GuestEd25519.supports imported then some .ed25519
  else if GuestContractId.supports imported then some .contractId
  else if GuestExecutable.supports imported then some .executable
  else if GuestExecutableUpdate.supports imported then some .executableUpdate
  else if GuestScalarField.supports imported then some .scalarField
  else if GuestInt256.supports imported then some .integer
  else if GuestMap.supports imported then some .map
  else if GuestSymbol.supports imported then some .symbol
  else if GuestVector.supports imported then some .vector
  else if GuestAuth.supports imported then some .authorization
  else if GuestError.supports imported then some .failure
  else if GuestEvents.supports imported then some .events
  else if GuestContext.supports imported then some .context
  else none

def link (wasm : Module) : Except Trap Unit := do
  for imported in wasm.imports do
    let single := { wasm with imports := #[imported] }
    match route imported with
    | some .storage => GuestStorage.linkImport wasm imported
    | some .integer => GuestInt256.link single
    | some .authorization => GuestAuth.link single
    | some .context => GuestContext.linkImport wasm imported
    | some .vector => GuestVector.linkImport wasm imported
    | some .map => GuestMap.linkImport wasm imported
    | some .symbol => GuestSymbol.linkImport wasm imported
    | some .contractTtl => GuestContractTtl.linkImport wasm imported
    | some .failure => GuestError.linkImport wasm imported
    | some .xdr => GuestXdr.linkImport wasm imported
    | some .events => GuestEvents.linkImport wasm imported
    | some .strkey => GuestStrKey.linkImport wasm imported
    | some .prng => GuestPrng.linkImport wasm imported
    | some .hash => GuestHash.linkImport wasm imported
    | some .ecdsa => GuestEcdsa.linkImport wasm imported
    | some .poseidon => GuestPoseidon.linkImport wasm imported
    | some .bls12381 => GuestBls12381.linkImport wasm imported
    | some .bn254 => GuestBn254.linkImport wasm imported
    | some .mlDsa => GuestMlDsa.linkImport wasm imported
    | some .ed25519 => GuestEd25519.linkImport wasm imported
    | some .contractId => GuestContractId.linkImport wasm imported
    | some .executable => GuestExecutable.linkImport wasm imported
    | some .executableUpdate => GuestExecutableUpdate.linkImport wasm imported
    | some .scalarField => GuestScalarField.linkImport wasm imported
    | none => throw .unsupportedImport

mutual
  /-- Every component of a storage key must support conversion to a ledger key. -/
  def admissibleStorageKey : RuntimeVal → Bool
    | .muxedAccount .. | .muxedContract .. => false
    | .vector items => admissibleVectorKey items
    | .map entries => admissibleMapKey entries
    | _ => true

  private def admissibleVectorKey : List RuntimeVal → Bool
    | [] => true
    | item :: rest => admissibleStorageKey item && admissibleVectorKey rest

  private def admissibleMapKey : List (RuntimeVal × RuntimeVal) → Bool
    | [] => true
    | (key, value) :: rest =>
      admissibleStorageKey key && admissibleStorageKey value && admissibleMapKey rest
end

def invoke (ctx : Context) : VM.Host State := fun imported args memory state =>
  match route imported with
  | some .storage =>
    let store := GuestExecutableStorage.projectStorage state.contractTtl state.store
    let validation := GuestExecutableStorage.validation ctx.ttlContext state.contractTtl
      GuestObjects.VectorEntry.value
    let reply := GuestStorage.invokeStorageValidated ctx.storage ctx.time GuestInt256.decode
      GuestVector.readEntry returnStoredValue admissibleStorageKey validation imported args memory
      ⟨store, state.objects, state.inadmissibleInstanceKeys⟩
    { result := reply.result, memory := reply.memory,
      state := match reply.result with
        | .error _ => state
        | .ok _ => { state with
            store := reply.state.store
            contractTtl := GuestExecutableStorage.projectReferences reply.state.store state.contractTtl
            objects := reply.state.objects
            inadmissibleInstanceKeys := reply.state.inadmissibleInstanceKeys } }
  | some .integer =>
    let reply := GuestInt256.invoke imported args memory state.objects
    { result := reply.result, memory := reply.memory, state := { state with objects := reply.state } }
  | some .authorization =>
    let reply := GuestAuth.invoke imported args memory ⟨state.auth, state.objects⟩
    { result := reply.result, memory := reply.memory,
      state := { state with auth := reply.state.auth, objects := reply.state.objects } }
  | some .context =>
    let reply := GuestContext.invoke ctx.ledgerInfo (some ctx.contractId) imported args memory state.objects
    { result := reply.result, memory := reply.memory, state := { state with objects := reply.state } }
  | some .vector =>
    let reply := GuestVector.invoke imported args memory state.objects
    { result := reply.result, memory := reply.memory, state := { state with objects := reply.state } }
  | some .map =>
    let reply := GuestMap.invoke imported args memory state.objects
    { result := reply.result, memory := reply.memory, state := { state with objects := reply.state } }
  | some .symbol =>
    let reply := GuestSymbol.invoke imported args memory state.objects
    { result := reply.result, memory := reply.memory, state := { state with objects := reply.state } }
  | some .contractTtl =>
    let references := GuestExecutableStorage.effectiveReferences state.store state.contractTtl
    let reply := GuestContractTtl.invoke ctx.ttlContext ctx.time ctx.contractId state.objects
      imported args memory references
    { result := reply.result, memory := reply.memory,
      state := match reply.result with
        | .error _ => state
        | .ok _ => { state with
            store := GuestExecutableStorage.projectStorage reply.state state.store
            contractTtl := reply.state } }
  | some .failure => GuestError.invoke imported args memory state
  | some .xdr =>
    let reply := GuestXdr.invoke imported args memory state.objects
    { result := reply.result, memory := reply.memory, state := { state with objects := reply.state } }
  | some .events =>
    let reply := GuestEvents.invoke ctx.contractId state.objects imported args memory state.events
    { result := reply.result, memory := reply.memory, state := { state with events := reply.state } }
  | some .strkey =>
    let reply := GuestStrKey.invoke imported args memory state.objects
    { result := reply.result, memory := reply.memory, state := { state with objects := reply.state } }
  | some .prng =>
    let reply := GuestPrng.invoke imported args memory ⟨state.objects, state.prngBase, state.prngFrame⟩
    { result := reply.result, memory := reply.memory,
      state := { state with
        objects := reply.state.objects
        prngBase := reply.state.base
        prngFrame := reply.state.frame } }
  | some .hash =>
    let reply := GuestHash.invoke imported args memory state.objects
    { result := reply.result, memory := reply.memory, state := { state with objects := reply.state } }
  | some .ecdsa =>
    let reply := GuestEcdsa.invoke imported args memory state.objects
    { result := reply.result, memory := reply.memory, state := { state with objects := reply.state } }
  | some .poseidon =>
    let reply := GuestPoseidon.invoke imported args memory state.objects
    { result := reply.result, memory := reply.memory, state := { state with objects := reply.state } }
  | some .bls12381 =>
    let reply := GuestBls12381.invoke imported args memory state.objects
    { result := reply.result, memory := reply.memory, state := { state with objects := reply.state } }
  | some .bn254 =>
    let reply := GuestBn254.invoke imported args memory state.objects
    { result := reply.result, memory := reply.memory, state := { state with objects := reply.state } }
  | some .mlDsa =>
    let reply := GuestMlDsa.invoke imported args memory state.objects
    { result := reply.result, memory := reply.memory, state := { state with objects := reply.state } }
  | some .ed25519 =>
    let reply := GuestEd25519.invoke imported args memory state.objects
    { result := reply.result, memory := reply.memory, state }
  | some .contractId =>
    let reply := GuestContractId.invoke ctx.ledgerInfo imported args memory state.objects
    { result := reply.result, memory := reply.memory, state := { state with objects := reply.state } }
  | some .executable =>
    let ledger := GuestExecutableStorage.effectiveReferences state.store state.contractTtl
    let accounts := match ctx.classic with
      | none => ctx.executableAccounts
      | some classic => fun who =>
        if Storage.Access.permits .readOnly (classic.footprint (.account who)) then
          .ok (state.classic.accounts who).isSome
        else .error .exceededLimit
    let reply := GuestExecutable.invoke accounts ctx.ttlContext ledger
      imported args memory state.objects
    { result := reply.result, memory := reply.memory, state := { state with objects := reply.state } }
  | some .executableUpdate =>
    let ledger := GuestExecutableStorage.effectiveReferences state.store state.contractTtl
    let reply := GuestExecutableUpdate.invoke ctx.ttlContext ctx.contractId state.objects
      imported args memory ⟨ledger, state.events⟩
    { result := reply.result, memory := reply.memory,
      state := match reply.result with
        | .error _ => state
        | .ok _ => { state with
            contractTtl := reply.state.ledger
            events := reply.state.events } }
  | some .scalarField =>
    let reply := GuestScalarField.invoke imported args memory state.objects
    { result := reply.result, memory := reply.memory, state := { state with objects := reply.state } }
  | none => { result := .error .unsupportedImport, memory, state }

def encodeArgumentWords (args : List RuntimeVal) (initial : GuestObjects.Table := #[]) :
    Except Trap (Array Word × GuestObjects.Table) := do
  let mut argv := #[]
  let mut objects := initial
  for arg in args do
    let (wire, next) ← GuestInt256.encode objects arg
    objects := next
    argv := argv.push wire
  return (argv, objects)

def encodeArgs (args : List RuntimeVal) : Except Trap (Array Wasm.Value × GuestObjects.Table) :=
  (encodeArgumentWords args).map fun (words, objects) => (words.map Wasm.Value.i64, objects)

def prepare (ctx : Context) (store : Store) (request : Request)
    (contractTtl : ContractTtl.State := fun _ => none) (classic : SacClassic.State := {}) :
    Except Trap (Array Wasm.Value × State) := do
  let (argv, objects) ← encodeArgs request.args
  let auth := SourceAccountAuth.State.start ctx.source
    ⟨ctx.contractId, request.functionName, request.args⟩ request.grants
  return (argv, ⟨startStorageFrame store, auth, objects, contractTtl, #[], ctx.initialPrng, none, [], classic, [], none⟩)

def finishInvocation (result : Option Wasm.Value) (state : State) :
    Except Trap (Invocation × LedgerState) := do
  let some (.i64 wire) := result | throw .typeMismatch
  let value ← GuestInt256.decode state.objects wire
  let value ← GuestError.checkReturn value
  unless state.inadmissibleInstanceKeys.isEmpty do
    throw (GuestStorage.errorTrap .invalidInput)
  return (⟨value, state.events⟩, ⟨commitStorageFrame state.store, state.contractTtl, state.classic⟩)

def runExportWithEvents (wasm : Module) (ctx : Context) (fuel : Nat) (ledger : LedgerState)
    (request : Request) : Except Trap (Invocation × LedgerState) := do
  link wasm
  let (argv, initial) ← prepare ctx ledger.store request ledger.contractTtl ledger.classic
  let (result, next) ← VM.runExport wasm (GuestBytes.withVisibleMemory wasm (invoke ctx))
    initial request.functionName argv fuel
  finishInvocation result next

def runExportOnLedger (wasm : Module) (ctx : Context) (fuel : Nat) (ledger : LedgerState)
    (request : Request) : Except Trap (RuntimeVal × LedgerState) :=
  (runExportWithEvents wasm ctx fuel ledger request).map fun (invocation, next) =>
    (invocation.value, next)

def runExport (wasm : Module) (ctx : Context) (fuel : Nat) (store : Store) (request : Request) :
    Except Trap (RuntimeVal × Store) :=
  (runExportOnLedger wasm ctx fuel { store } request).map fun (value, ledger) =>
    (value, ledger.store)

def run (wasm : Module) (ctx : Context) (store : Store) (requests : List Request)
    (fuel : Nat := 10000) : List (Except Trap RuntimeVal) × Store :=
  Transaction.run (runExport wasm ctx fuel) store requests

def runOnLedger (wasm : Module) (ctx : Context) (ledger : LedgerState)
    (requests : List Request) (fuel : Nat := 10000) :
    List (Except Trap RuntimeVal) × LedgerState :=
  Transaction.run (runExportOnLedger wasm ctx fuel) ledger requests

def runOnLedgerWithEvents (wasm : Module) (ctx : Context) (ledger : LedgerState)
    (requests : List Request) (fuel : Nat := 10000) :
    List (Except Trap Invocation) × LedgerState :=
  Transaction.run (runExportWithEvents wasm ctx fuel) ledger requests

theorem finish_commits_events_and_storage (result : Option Wasm.Value) (state : State)
    (invocation : Invocation) (next : LedgerState)
    (finished : finishInvocation result state = .ok (invocation, next)) :
    invocation.events = state.events ∧ next.store = commitStorageFrame state.store ∧
      next.contractTtl = state.contractTtl := by
  unfold finishInvocation at finished
  split at finished
  · rename_i wire
    cases decoded : GuestInt256.decode state.objects wire with
    | error error => simp [decoded, Bind.bind, Except.bind] at finished
    | ok value =>
      cases checked : GuestError.checkReturn value with
      | error error => simp [decoded, checked, Bind.bind, Except.bind] at finished
      | ok returned =>
        simp [decoded, checked, Bind.bind, Except.bind] at finished
        split at finished
        · obtain ⟨rfl, rfl⟩ := finished
          exact ⟨rfl, rfl, rfl⟩
        · contradiction
  · simp at finished

theorem finish_returned_error_discards_events (state : State) (wire : Word)
    (error : ScError) (trap : Trap)
    (decoded : GuestInt256.decode state.objects wire = .ok (.error error))
    (rejected : GuestError.checkReturn (.error error) = .error trap) :
    finishInvocation (some (.i64 wire)) state = .error trap := by
  simp [finishInvocation, decoded, rejected, Bind.bind, Except.bind]

theorem finish_rejects_inadmissible_instance_key (state : State) (wire : Word)
    (value returned : RuntimeVal)
    (decoded : GuestInt256.decode state.objects wire = .ok value)
    (checked : GuestError.checkReturn value = .ok returned)
    (pending : state.inadmissibleInstanceKeys.isEmpty = false) :
    finishInvocation (some (.i64 wire)) state = .error (GuestStorage.errorTrap .invalidInput) := by
  simp [finishInvocation, decoded, checked, pending, Bind.bind, Except.bind] <;> rfl

theorem run_with_events_failed_head (wasm : Module) (ctx : Context) (fuel : Nat)
    (ledger : LedgerState) (request : Request) (rest : List Request) (trap : Trap)
    (failed : runExportWithEvents wasm ctx fuel ledger request = .error trap) :
    runOnLedgerWithEvents wasm ctx ledger (request :: rest) fuel =
      (.error trap :: (runOnLedgerWithEvents wasm ctx ledger rest fuel).1,
        (runOnLedgerWithEvents wasm ctx ledger rest fuel).2) :=
  Transaction.run_failed_head (runExportWithEvents wasm ctx fuel) ledger request rest trap failed

theorem run_with_events_rejected_instance_key (wasm : Module) (ctx : Context) (fuel : Nat)
    (ledger : LedgerState) (request : Request) (rest : List Request)
    (args : Array Wasm.Value) (initial frame : State) (wire : Word) (value returned : RuntimeVal)
    (linked : link wasm = .ok ())
    (prepared : prepare ctx ledger.store request ledger.contractTtl ledger.classic = .ok (args, initial))
    (executed : VM.runExport wasm (GuestBytes.withVisibleMemory wasm (invoke ctx))
      initial request.functionName args fuel = .ok (some (.i64 wire), frame))
    (decoded : GuestInt256.decode frame.objects wire = .ok value)
    (checked : GuestError.checkReturn value = .ok returned)
    (pending : frame.inadmissibleInstanceKeys.isEmpty = false) :
    runOnLedgerWithEvents wasm ctx ledger (request :: rest) fuel =
      (.error (GuestStorage.errorTrap .invalidInput) ::
        (runOnLedgerWithEvents wasm ctx ledger rest fuel).1,
        (runOnLedgerWithEvents wasm ctx ledger rest fuel).2) := by
  apply run_with_events_failed_head
  simp [runExportWithEvents, linked, prepared, executed, Bind.bind, Except.bind,
    finish_rejects_inadmissible_instance_key frame wire value returned decoded checked pending]

theorem run_with_events_vm_trap (wasm : Module) (ctx : Context) (fuel : Nat)
    (ledger : LedgerState) (request : Request) (rest : List Request)
    (args : Array Wasm.Value) (initial : State) (trap : Trap)
    (linked : link wasm = .ok ())
    (prepared : prepare ctx ledger.store request ledger.contractTtl ledger.classic = .ok (args, initial))
    (failed : VM.runExport wasm (GuestBytes.withVisibleMemory wasm (invoke ctx))
      initial request.functionName args fuel = .error trap) :
    runOnLedgerWithEvents wasm ctx ledger (request :: rest) fuel =
      (.error trap :: (runOnLedgerWithEvents wasm ctx ledger rest fuel).1,
        (runOnLedgerWithEvents wasm ctx ledger rest fuel).2) := by
  apply run_with_events_failed_head
  simp [runExportWithEvents, linked, prepared, failed, Bind.bind, Except.bind]

theorem run_with_events_rejected_return (wasm : Module) (ctx : Context) (fuel : Nat)
    (ledger : LedgerState) (request : Request) (rest : List Request)
    (args : Array Wasm.Value) (initial frame : State) (wire : Word) (error : ScError) (trap : Trap)
    (linked : link wasm = .ok ())
    (prepared : prepare ctx ledger.store request ledger.contractTtl ledger.classic = .ok (args, initial))
    (executed : VM.runExport wasm (GuestBytes.withVisibleMemory wasm (invoke ctx))
      initial request.functionName args fuel = .ok (some (.i64 wire), frame))
    (decoded : GuestInt256.decode frame.objects wire = .ok (.error error))
    (rejected : GuestError.checkReturn (.error error) = .error trap) :
    runOnLedgerWithEvents wasm ctx ledger (request :: rest) fuel =
      (.error trap :: (runOnLedgerWithEvents wasm ctx ledger rest fuel).1,
        (runOnLedgerWithEvents wasm ctx ledger rest fuel).2) := by
  apply run_with_events_failed_head
  simp [runExportWithEvents, linked, prepared, executed, Bind.bind, Except.bind,
    finish_returned_error_discards_events frame wire error trap decoded rejected]

theorem equal_decoded_keys_select_same_slot (ctx : Context) (durability : Storage.Durability)
    (initial later : GuestObjects.Table) (leftWire rightWire : Word) (key : RuntimeVal)
    (left : GuestInt256.decode initial leftWire = .ok key)
    (right : GuestInt256.decode later rightWire = .ok key) :
    (GuestInt256.decode initial leftWire).map (ctx.storage.slot durability) =
      (GuestInt256.decode later rightWire).map (ctx.storage.slot durability) := by
  rw [left, right]

theorem distinct_numeric_key_types (ctx : Context) (durability : Storage.Durability)
    (value : BitVec 64) :
    ctx.storage.slot durability (.u64 value) ≠
      ctx.storage.slot durability (.int128 .unsigned (value.setWidth 128)) := by
  simp [Storage.Context.slot]

theorem distinct_contract_slots (first second : Context) (durability : Storage.Durability)
    (key : RuntimeVal) (distinct : first.contractId ≠ second.contractId) :
    first.storage.slot durability key ≠ second.storage.slot durability key := by
  simpa [Storage.Context.slot, Context.contractId] using distinct

theorem run_on_ledger_failed_head (wasm : Module) (ctx : Context) (fuel : Nat)
    (ledger : LedgerState) (request : Request) (rest : List Request) (trap : Trap)
    (failed : runExportOnLedger wasm ctx fuel ledger request = .error trap) :
    runOnLedger wasm ctx ledger (request :: rest) fuel =
      (.error trap :: (runOnLedger wasm ctx ledger rest fuel).1,
        (runOnLedger wasm ctx ledger rest fuel).2) :=
  Transaction.run_failed_head (runExportOnLedger wasm ctx fuel) ledger request rest trap failed

theorem storage_preserves_auth (ctx : Context) (imported : Import) (args : Array Wasm.Value)
    (memory : Option MemoryState) (state : State) (routed : route imported = some .storage) :
    (invoke ctx imported args memory state).state.auth = state.auth := by
  simp only [invoke, routed]
  split <;> rfl

theorem integer_preserves_store_and_auth (ctx : Context) (imported : Import) (args : Array Wasm.Value)
    (memory : Option MemoryState) (state : State) (routed : route imported = some .integer) :
    let next := (invoke ctx imported args memory state).state
    next.store = state.store ∧ next.auth = state.auth := by
  simp [invoke, routed]

theorem authorization_preserves_store (ctx : Context) (imported : Import) (args : Array Wasm.Value)
    (memory : Option MemoryState) (state : State) (routed : route imported = some .authorization) :
    (invoke ctx imported args memory state).state.store = state.store := by
  simp [invoke, routed]

theorem context_preserves_store_and_auth (ctx : Context) (imported : Import) (args : Array Wasm.Value)
    (memory : Option MemoryState) (state : State) (routed : route imported = some .context) :
    let next := (invoke ctx imported args memory state).state
    next.store = state.store ∧ next.auth = state.auth := by
  simp [invoke, routed]

theorem vector_preserves_store_and_auth (ctx : Context) (imported : Import) (args : Array Wasm.Value)
    (memory : Option MemoryState) (state : State) (routed : route imported = some .vector) :
    let next := (invoke ctx imported args memory state).state
    next.store = state.store ∧ next.auth = state.auth := by
  simp [invoke, routed]

theorem contract_ttl_preserves_data_and_auth (ctx : Context) (imported : Import)
    (args : Array Wasm.Value) (memory : Option MemoryState) (state : State)
    (routed : route imported = some .contractTtl) :
    let next := (invoke ctx imported args memory state).state
    (∀ slot, GuestExecutableStorage.refOfSlot slot = none → next.store slot = state.store slot) ∧
      next.auth = state.auth := by
  simp only [invoke, routed]
  split
  · exact ⟨fun _ _ => rfl, rfl⟩
  · exact ⟨fun _ h => GuestExecutableStorage.storage_projection_ordinary _ _ _ h, rfl⟩

theorem runExport_vm_error (wasm : Module) (ctx : Context) (fuel : Nat) (store : Store)
    (request : Request) (args : Array Wasm.Value) (initial : State) (trap : Trap)
    (linked : link wasm = .ok ())
    (prepared : prepare ctx store request = .ok (args, initial))
    (failed : VM.runExport wasm (GuestBytes.withVisibleMemory wasm (invoke ctx))
      initial request.functionName args fuel = .error trap) :
    runExport wasm ctx fuel store request = .error trap := by
  simp [runExport, runExportOnLedger, runExportWithEvents, linked, prepared, failed,
    Bind.bind, Except.bind, Except.map]

theorem run_failed_head (wasm : Module) (ctx : Context) (fuel : Nat) (store : Store)
    (request : Request) (rest : List Request) (trap : Trap)
    (failed : runExport wasm ctx fuel store request = .error trap) :
    run wasm ctx store (request :: rest) fuel =
      (.error trap :: (run wasm ctx store rest fuel).1, (run wasm ctx store rest fuel).2) :=
  Transaction.run_failed_head (runExport wasm ctx fuel) store request rest trap failed

/-- A trapped VM call leaves the same committed store for every later request. -/
theorem run_vm_trap_rolls_back (wasm : Module) (ctx : Context) (fuel : Nat) (store : Store)
    (request : Request) (rest : List Request) (args : Array Wasm.Value) (initial : State)
    (trap : Trap) (linked : link wasm = .ok ())
    (prepared : prepare ctx store request = .ok (args, initial))
    (failed : VM.runExport wasm (GuestBytes.withVisibleMemory wasm (invoke ctx))
      initial request.functionName args fuel = .error trap) :
    run wasm ctx store (request :: rest) fuel =
      (.error trap :: (run wasm ctx store rest fuel).1, (run wasm ctx store rest fuel).2) :=
  run_failed_head wasm ctx fuel store request rest trap
    (runExport_vm_error wasm ctx fuel store request args initial trap linked prepared failed)

end SorobanLean.Host.GuestLedger
