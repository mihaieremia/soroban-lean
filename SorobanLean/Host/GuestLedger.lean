import SorobanLean.Host.GuestAuth
import SorobanLean.Host.GuestContext
import SorobanLean.Host.GuestMap
import SorobanLean.Host.GuestSymbol
import SorobanLean.Host.Transaction

namespace SorobanLean.Host.GuestLedger

open SorobanLean.Wasm

abbrev Word := GuestObjects.Word
abbrev Store := Storage.State Unit Word RuntimeVal

structure Context where
  storage : GuestStorage.Ctx
  time : Storage.LedgerTime := GuestStorage.defaultTime
  source : SourceAccountAuth.Account
  contractId : Auth.ContractId
  /-- Ledger metadata for getters. Supply storage time and TTL bounds from the same ledger. -/
  ledgerInfo : Option LedgerContext.Info := none

structure State where
  store : Store
  auth : SourceAccountAuth.State
  objects : GuestObjects.Table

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
  deriving DecidableEq

def route (imported : Import) : Option ImportGroup :=
  if (GuestStorage.arity imported).isSome then some .storage
  else if GuestInt256.supports imported then some .integer
  else if GuestMap.supports imported then some .map
  else if GuestSymbol.supports imported then some .symbol
  else if GuestVector.supports imported then some .vector
  else if GuestAuth.supports imported then some .authorization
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
    | none => throw .unsupportedImport

def invoke (ctx : Context) : VM.Host State := fun imported args memory state =>
  match route imported with
  | some .storage =>
    let reply := GuestStorage.invokeStorage ctx.storage ctx.time GuestInt256.readStorageKey
      GuestInt256.decode GuestInt256.encode imported args memory ⟨state.store, state.objects⟩
    { result := reply.result, memory := reply.memory,
      state := { state with store := reply.state.store, objects := reply.state.objects } }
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
  | none => { result := .error .unsupportedImport, memory, state }

def prepare (ctx : Context) (store : Store) (request : Request) :
    Except Trap (Array Wasm.Value × State) := do
  let mut argv := #[]
  let mut objects := #[]
  for arg in request.args do
    let (wire, next) ← GuestInt256.encode objects arg
    objects := next
    argv := argv.push (.i64 wire)
  let auth := SourceAccountAuth.State.start ctx.source
    ⟨ctx.contractId, request.functionName, request.args⟩ request.grants
  return (argv, ⟨store, auth, objects⟩)

def runExport (wasm : Module) (ctx : Context) (fuel : Nat) (store : Store) (request : Request) :
    Except Trap (RuntimeVal × Store) := do
  link wasm
  let (argv, initial) ← prepare ctx store request
  let (result, next) ← VM.runExport wasm (GuestBytes.withVisibleMemory wasm (invoke ctx))
    initial request.functionName argv fuel
  let some (.i64 wire) := result | throw .typeMismatch
  return (← GuestInt256.decode next.objects wire, next.store)

def run (wasm : Module) (ctx : Context) (store : Store) (requests : List Request)
    (fuel : Nat := 10000) : List (Except Trap RuntimeVal) × Store :=
  Transaction.run (runExport wasm ctx fuel) store requests

theorem storage_preserves_auth (ctx : Context) (imported : Import) (args : Array Wasm.Value)
    (memory : Option MemoryState) (state : State) (routed : route imported = some .storage) :
    (invoke ctx imported args memory state).state.auth = state.auth := by
  simp [invoke, routed]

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

theorem runExport_vm_error (wasm : Module) (ctx : Context) (fuel : Nat) (store : Store)
    (request : Request) (args : Array Wasm.Value) (initial : State) (trap : Trap)
    (linked : link wasm = .ok ())
    (prepared : prepare ctx store request = .ok (args, initial))
    (failed : VM.runExport wasm (GuestBytes.withVisibleMemory wasm (invoke ctx))
      initial request.functionName args fuel = .error trap) :
    runExport wasm ctx fuel store request = .error trap := by
  simp [runExport, linked, prepared, failed, Bind.bind, Except.bind]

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
