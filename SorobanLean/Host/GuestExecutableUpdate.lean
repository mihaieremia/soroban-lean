import SorobanLean.Host.GuestContractTtl
import SorobanLean.Host.GuestEvents

namespace SorobanLean.Host.GuestExecutableUpdate

open SorobanLean.Wasm
open GuestObjects (Table Word)

structure State where
  ledger : ContractTtl.State
  events : GuestEvents.Buffer

inductive Target where
  | wasm (hash : ContractTtl.Hash)
  | reference (reference : ContractTtl.RefKey)

def Target.key : Target → ContractTtl.Key
  | .wasm hash => .code hash
  | .reference ref => .reference ref

def Target.executable : Target → ContractTtl.Executable
  | .wasm hash => .wasm hash
  | .reference ref => .externalRef ref

/-- System events encode the stored executable, including the owner and tag for a reference. -/
def executableValue : ContractTtl.Executable → RuntimeVal
  | .wasm hash => .vector [.symbol "Wasm".toUTF8, .bytes (Int256Codec.u256_val_to_be_bytes hash)]
  | .stellarAsset => .vector [.symbol "StellarAsset".toUTF8]
  | .externalRef reference =>
    .vector [.symbol "ExternalRef".toUTF8,
      .map [(.symbol "owner".toUTF8, reference.owner), (.symbol "tag".toUTF8, .string reference.tag)]]

def updateEvent (events : GuestEvents.Buffer) (current : ContractTtl.Hash)
    (old new : ContractTtl.Executable) : GuestEvents.Buffer :=
  GuestEvents.recordSystem events current
    [.symbol "executable_update".toUTF8, executableValue old, executableValue new] (.vector [])

theorem update_event_order (events : GuestEvents.Buffer) (current : ContractTtl.Hash)
    (old new : ContractTtl.Executable) :
    (updateEvent events current old new).toList = events.toList ++
      [⟨current, [.symbol "executable_update".toUTF8, executableValue old, executableValue new],
        .vector [], true⟩] := by
  simp [updateEvent, GuestEvents.recordSystem]

/-- The upgrade checks that the code or reference entry exists. An external
reference's stored hash is resolved when the executable is later used. -/
def update (ctx : ContractTtl.Context) (current : ContractTtl.Hash)
    (state : State) (target : Target) : Except Trap State := do
  let present ← (Storage.hasContractData ctx state.ledger .persistent target.key).mapError
    GuestStorage.errorTrap
  unless present do throw (GuestStorage.errorTrap .missingValue)
  let old ← (ContractTtl.loadInstance ctx state.ledger current).mapError GuestContractTtl.errorTrap
  let next ← (Storage.putContractData ctx state.ledger .persistent (.instance current)
    (.instance target.executable)).mapError GuestStorage.errorTrap
  return ⟨next, updateEvent state.events current old target.executable⟩

private inductive Operation where
  | wasm | reference

private def operation (imported : Import) : Option Operation :=
  match imported.moduleName, imported.fieldName with
  | "l", "6" => some .wasm
  | "l", "j" => some .reference
  | _, _ => none

def supports (imported : Import) : Bool := (operation imported).isSome

def linkImport (wasm : Module) (imported : Import) : Except Trap Unit := do
  let some op := operation imported | throw .unsupportedImport
  let arity ← match op with
    | .wasm => pure 1
    | .reference => do
      let version ← (SorobanMeta.check wasm).mapError fun error =>
        .hostError error.scError.1 error.scError.2
      if version.protocol < 28 then throw (.hostError 1 6)
      pure 2
  let some signature := wasm.types[imported.typeIndex]? | throw .badIndex
  unless signature.params == Array.replicate arity .i64 && signature.result == some .i64 do
    throw .typeMismatch

def readHash (objects : Table) (wire : Word) : Except Trap ContractTtl.Hash := do
  let bytes ← GuestObjects.readBytesArgument objects wire
  (Int256Codec.u256_val_from_be_bytes bytes).mapError fun _ => .hostError 4 9

def readReference (objects : Table) (owner tag : Word) : Except Trap ContractTtl.RefKey := do
  let address ← GuestObjects.readAddress objects (GuestObjects.canonicalObjectWord owner)
  let bytes ← (GuestObjects.readExecutableTag objects (GuestObjects.canonicalObjectWord tag)).mapError
    fun _ => GuestObjects.invalidValue
  return ⟨address, bytes⟩

private def execute (ctx : ContractTtl.Context) (current : ContractTtl.Hash)
    (objects : Table) (state : State) : Operation → List Wasm.Value → Except Trap State
  | .wasm, [.i64 wire] => do update ctx current state (.wasm (← readHash objects wire))
  | .reference, [.i64 owner, .i64 tag] => do
    update ctx current state (.reference (← readReference objects owner tag))
  | _, _ => .error .typeMismatch

def invoke (ctx : ContractTtl.Context) (current : ContractTtl.Hash) (objects : Table) :
    VM.Host State := fun imported args memory state =>
  let result : Except Trap State := match operation imported with
    | none => .error .unsupportedImport
    | some op => execute ctx current objects state op args.toList
  match result with
  | .ok next => { result := .ok (some (.i64 Value.fromVoid)), memory, state := next }
  | .error error => { result := .error error, memory, state }

theorem update_missing_target (ctx : ContractTtl.Context) (current : ContractTtl.Hash)
    (state : State) (target : Target)
    (missing : Storage.hasContractData ctx state.ledger .persistent target.key = .ok false) :
    update ctx current state target = .error (.hostError 3 3) := by
  simp [update, missing, GuestStorage.errorTrap, Except.mapError, Bind.bind, Except.bind,
    throw, throwThe, MonadExceptOf.throw]

theorem update_target_access (ctx : ContractTtl.Context) (current : ContractTtl.Hash)
    (state : State) (target : Target) (error : Storage.Error)
    (denied : Storage.hasContractData ctx state.ledger .persistent target.key = .error error) :
    update ctx current state target = .error (GuestStorage.errorTrap error) := by
  simp [update, denied, Except.mapError, Bind.bind, Except.bind]

theorem update_instance_write_denied (ctx : ContractTtl.Context) (current : ContractTtl.Hash)
    (state : State) (target : Target) (old : ContractTtl.Executable) (error : Storage.Error)
    (present : Storage.hasContractData ctx state.ledger .persistent target.key = .ok true)
    (loaded : ContractTtl.loadInstance ctx state.ledger current = .ok old)
    (denied : Storage.enforce ctx (ContractTtl.slot (.instance current)) .readWrite = .error error) :
    update ctx current state target = .error (GuestStorage.errorTrap error) := by
  have failed : Storage.putContractData ctx state.ledger .persistent (.instance current)
      (.instance target.executable) = .error error := by
    rw [Storage.put_contract_data_spec, ContractTtl.context_slot, denied]
  simp [update, present, loaded, failed, Except.mapError, Bind.bind, Except.bind]

theorem update_preserves_state (ctx : ContractTtl.Context) (current : ContractTtl.Hash)
    (state next : State) (target : Target)
    (success : update ctx current state target = .ok next) :
    Storage.valueAt next.ledger (ContractTtl.slot (.instance current)) =
        some (.instance target.executable) ∧
      Storage.ttlAt next.ledger (ContractTtl.slot (.instance current)) =
        Storage.ttlAt state.ledger (ContractTtl.slot (.instance current)) ∧
      (∀ other, other ≠ ContractTtl.slot (.instance current) → next.ledger other = state.ledger other) ∧
      ∃ old, ContractTtl.loadInstance ctx state.ledger current = .ok old ∧
        next.events = updateEvent state.events current old target.executable := by
  unfold update at success
  cases want : Storage.hasContractData ctx state.ledger .persistent target.key with
  | error error => simp [want, Except.mapError, Bind.bind, Except.bind] at success
  | ok present =>
    cases present
    · simp [want, Except.mapError, Bind.bind, Except.bind, throw, throwThe,
        MonadExceptOf.throw] at success
    · cases loaded : ContractTtl.loadInstance ctx state.ledger current with
      | error error => simp [want, loaded, Except.mapError, Bind.bind, Except.bind] at success
      | ok old =>
        cases wrote : Storage.putContractData ctx state.ledger .persistent (.instance current)
            (.instance target.executable) with
        | error error =>
          simp [want, loaded, wrote, Except.mapError, Bind.bind, Except.bind] at success
        | ok ledger =>
          simp [want, loaded, wrote, Except.mapError, Bind.bind, Except.bind,
            Pure.pure, Except.pure] at success
          subst next
          have effect := Storage.put_contract_data_effect _ _ _ _ _ _ wrote
          simp only [ContractTtl.context_slot] at effect
          refine ⟨effect.1, effect.2.1.trans ?_, effect.2.2, old, rfl, rfl⟩
          cases entry : state.ledger (ContractTtl.slot (.instance current)) with
          | some entry => simp [entry, Storage.ttlAt]
          | none =>
            have read := Storage.enforce_read_of_write ctx _
              (Storage.write_access_of_put_contract_data_ok _ _ _ _ _ _ wrote)
            have denied := ContractTtl.load_instance_missing ctx state.ledger current
              (by simpa only [ContractTtl.context_slot] using read) entry
            rw [denied] at loaded
            contradiction

theorem update_wasm_wire (ctx : ContractTtl.Context) (current : ContractTtl.Hash)
    (state next : State) (objects : Table) (memory : Option MemoryState) (wire : Word)
    (hash : ContractTtl.Hash) (read : readHash objects wire = .ok hash)
    (success : update ctx current state (.wasm hash) = .ok next) :
    invoke ctx current objects ⟨"l", "6", 0⟩ #[.i64 wire] memory state =
      { result := .ok (some (.i64 Value.fromVoid)), memory, state := next } := by
  simp [invoke, operation, execute, read, success, Bind.bind, Except.bind]

theorem update_reference_wire (ctx : ContractTtl.Context) (current : ContractTtl.Hash)
    (state next : State) (objects : Table) (memory : Option MemoryState) (owner tag : Word)
    (reference : ContractTtl.RefKey) (read : readReference objects owner tag = .ok reference)
    (success : update ctx current state (.reference reference) = .ok next) :
    invoke ctx current objects ⟨"l", "j", 0⟩ #[.i64 owner, .i64 tag] memory state =
      { result := .ok (some (.i64 Value.fromVoid)), memory, state := next } := by
  simp [invoke, operation, execute, read, success, Bind.bind, Except.bind]

theorem invoke_error_keeps_state (ctx : ContractTtl.Context) (current : ContractTtl.Hash)
    (objects : Table) (imported : Import) (args : Array Wasm.Value)
    (memory : Option MemoryState) (state : State) (error : Trap)
    (failed : (invoke ctx current objects imported args memory state).result = .error error) :
    (invoke ctx current objects imported args memory state).state = state := by
  cases op : operation imported with
  | none => simp [invoke, op]
  | some command =>
    cases ran : execute ctx current objects state command args.toList with
    | error => simp [invoke, op, ran]
    | ok => simp [invoke, op, ran] at failed

end SorobanLean.Host.GuestExecutableUpdate
