import SorobanLean.Host.GuestObjects
import SorobanLean.Host.GuestVector
import SorobanLean.Host.GuestStorage
import SorobanLean.Host.SourceAccountAuth
import SorobanLean.Host.StrKey

namespace SorobanLean.Host.GuestAuth

open SorobanLean.Wasm

abbrev Word := GuestObjects.Word

def toAuthValue : GuestObjects.Scalar → SourceAccountAuth.Value
  | .u64 value => .u64 value
  | .address account => .address account

structure State where
  auth : SourceAccountAuth.State
  objects : GuestObjects.Table := #[]

def authTrap : SourceAccountAuth.Error → Trap
  | .invalidAction => .hostError 9 6
  | .internalError => .hostError 2 7

private inductive Op where
  | readU64
  | makeU64
  | require
  | requireFor
  | addInvoker
  | vecFromMemory

private def operation (imported : Import) : Option Op :=
  match imported.moduleName, imported.fieldName with
  | "i", "0" => some .readU64
  | "i", "_" => some .makeU64
  | "a", "0" => some .require
  | "a", "_" => some .requireFor
  | "a", "3" => some .addInvoker
  | "v", "g" => some .vecFromMemory
  | _, _ => none

private def Op.arity : Op → Nat
  | .readU64 | .makeU64 | .require | .addInvoker => 1
  | .requireFor | .vecFromMemory => 2

def supports (imported : Import) : Bool := (operation imported).isSome

def link (wasm : Module) : Except Trap Unit := do
  for imported in wasm.imports do
    let some op := operation imported | throw .unsupportedImport
    let some sig := wasm.types[imported.typeIndex]? | throw .badIndex
    if sig.params != Array.replicate op.arity .i64 || sig.result != some .i64 then
      throw .typeMismatch

private def authorize (state : State) (account : GuestObjects.Account)
    (args : Auth.Args SourceAccountAuth.Value) : Except Trap (Word × State) :=
  ((SourceAccountAuth.authorize state.auth account args).mapError authTrap).map fun next =>
    (Value.fromVoid, { state with auth := next })

private def contractAuthTrap : SourceAccountAuth.Error → Trap
  | .internalError => .hostError 9 7
  | .invalidAction => authTrap .invalidAction

/-- Direct callers authorize their immediate calls. More distant callers
    authorize descendants by declaring matching invoker grants. -/
private def authorizeAddress (state : State) (args : Auth.Args SourceAccountAuth.Value) :
    RuntimeVal → Except Trap (Word × State)
  | .address account => authorize state account args
  | .contractAddress contractId =>
    ((SourceAccountAuth.authorizeContract state.auth contractId args).mapError contractAuthTrap).map
      fun next => (Value.fromVoid, { state with auth := next })
  | _ => .error GuestObjects.invalidValue

private def newObject (state : State) (object : GuestObjects.Object) : Except Trap (Word × State) :=
  (GuestObjects.alloc state.objects object).map fun (wire, objects) =>
    (wire, { state with objects })

def readVectorMemory (table : GuestObjects.Table) (memory : MemoryState) (position count : UInt32) :
    Except Trap (List RuntimeVal) :=
  (GuestVector.readFromMemory table (some memory) position.toNat count.toNat).map
    (List.map GuestObjects.VectorEntry.value)

theorem read_vector_memory_out_of_bounds (table : GuestObjects.Table) (memory : MemoryState)
    (position count : UInt32) (fits : position.toNat + 8 * count.toNat < 2^32)
    (outside : memory.bytes.size < position.toNat + 8 * count.toNat) :
    readVectorMemory table memory position count = .error BytesMemory.memoryIndexBounds := by
  simp [readVectorMemory, GuestVector.readFromMemory, GuestValueMemory.readWords,
    GuestValueMemory.range_out_of_bounds _ _ _ fits outside, Bind.bind, Except.bind, Except.map]

private def execute (state : State) (memory : Option MemoryState) :
    Op → List Wasm.Value → Except Trap (Word × State)
  | .readU64, [.i64 ref] =>
    (GuestObjects.readU64 state.objects ref).map (·, state)
  | .makeU64, [.i64 raw] => newObject state (.scalar (.u64 raw))
  | .require, [.i64 who] => do
    authorizeAddress state .current (← GuestObjects.readAddress state.objects who)
  | .requireFor, [.i64 who, .i64 vector] => do
    let address ← GuestObjects.readAddress state.objects who
    let values ← GuestObjects.readVector state.objects vector
    authorizeAddress state (.explicit values) address
  | .addInvoker, [.i64 vector] => do
    let entries ← GuestObjects.readVector state.objects vector
    let grants ← InvokerAuth.decode entries
    let next ← (state.auth.addInvokerGrants grants).mapError authTrap
    return (Value.fromVoid, { state with auth := next })
  | .vecFromMemory, [.i64 rawPosition, .i64 rawCount] => do
    let position ← GuestStorage.decodeU32 rawPosition
    let count ← GuestStorage.decodeU32 rawCount
    let entries ← GuestVector.readFromMemory state.objects memory position.toNat count.toNat
    newObject state (.vector entries)
  | _, _ => .error .typeMismatch

private def wrap (memory : Option MemoryState) (state : State) :
    Except Trap (Word × State) → VM.HostReply State
  | .error error => { result := .error error, memory, state }
  | .ok (wire, next) => { result := .ok (some (.i64 wire)), memory, state := next }

def invoke : VM.Host State := fun imported args memory state =>
  let result := match operation imported with
    | none => .error .unsupportedImport
    | some op => execute state memory op args.toList
  wrap memory state result

/-- Decode only authorization operations whose execution depends on the manager. -/
inductive Request where
  | require (address : StrKey.Address) (args : Auth.Args RuntimeVal)
  | addInvoker (trees : List (Auth.Tree RuntimeVal))

private def decodeAddress (objects : GuestObjects.Table) (wire : Word) : Except Trap StrKey.Address := do
  match ← GuestObjects.readAddress objects wire with
  | .address account => return .account account
  | .contractAddress id => return .contract id
  | _ => throw GuestObjects.invalidValue

def decodeRequest (objects : GuestObjects.Table) (imported : Import) (args : Array Wasm.Value) :
    Option (Except Trap Request) :=
  match operation imported with
  | some .require => some <| do
    let [.i64 who] := args.toList | throw .typeMismatch
    return .require (← decodeAddress objects who) .current
  | some .requireFor => some <| do
    let [.i64 who, .i64 vector] := args.toList | throw .typeMismatch
    let address ← decodeAddress objects who
    return .require address (.explicit (← GuestObjects.readVector objects vector))
  | some .addInvoker => some <| do
    let [.i64 vector] := args.toList | throw .typeMismatch
    return .addInvoker (← InvokerAuth.decode (← GuestObjects.readVector objects vector))
  | _ => none

def runExport (wasm : Module) (source : SourceAccountAuth.Account)
    (contractId : Auth.ContractId) (grants : List (Auth.Tree SourceAccountAuth.Value))
    (name : String) (args : List GuestObjects.Scalar) (fuel : Nat := 10000) :
    Except Trap Word := do
  link wasm
  let mut objects := #[]
  let mut argv := #[]
  for arg in args do
    let (wire, next) ← GuestObjects.encode objects arg
    objects := next
    argv := argv.push (.i64 wire)
  let auth := SourceAccountAuth.State.start source ⟨contractId, name, args.map toAuthValue⟩ grants
  let (result, next) ← VM.runExport wasm (GuestBytes.withVisibleMemory wasm invoke) { auth, objects } name argv fuel
  let some (.i64 wire) := result | throw .typeMismatch
  let .u64 value ← GuestObjects.decode next.objects wire | throw .typeMismatch
  return value

private theorem readAddress_of_readAccount (objects : GuestObjects.Table) (wire : Word)
    (account : GuestObjects.Account) (decoded : GuestObjects.readAccount objects wire = .ok account) :
    GuestObjects.readAddress objects wire = .ok (.address account) := by
  cases entry : GuestObjects.lookup objects wire with
  | error => simp [GuestObjects.readAccount, entry, Bind.bind, Except.bind] at decoded
  | ok object =>
    unfold GuestObjects.readAccount at decoded
    simp only [entry, Bind.bind, Except.bind] at decoded
    split at decoded
    · cases decoded
      simp [GuestObjects.readAddress, entry, Bind.bind, Except.bind, Pure.pure, Except.pure]
    · contradiction

theorem require_auth_wire (state : State) (memory : Option MemoryState) (rawAccount : Word)
    (account : GuestObjects.Account)
    (decoded : GuestObjects.readAccount state.objects rawAccount = .ok account) :
    invoke ⟨"a", "0", 0⟩ #[.i64 rawAccount] memory state =
      match SourceAccountAuth.authorize state.auth account .current with
      | .error error => { result := .error (authTrap error), memory, state }
      | .ok next => {
          result := .ok (some (.i64 Value.fromVoid))
          memory
          state := { state with auth := next } } := by
  cases auth : SourceAccountAuth.authorize state.auth account .current <;>
    simp [invoke, operation, execute, readAddress_of_readAccount _ _ _ decoded,
      authorizeAddress, authorize, auth, wrap,
      Bind.bind, Except.bind, Except.map, Except.mapError]

theorem require_auth_for_args_wire (state : State) (memory : Option MemoryState)
    (rawAccount rawVector : Word) (account : GuestObjects.Account) (values : List RuntimeVal)
    (accountDecoded : GuestObjects.readAccount state.objects rawAccount = .ok account)
    (vectorDecoded : GuestObjects.readVector state.objects rawVector = .ok values) :
    invoke ⟨"a", "_", 0⟩ #[.i64 rawAccount, .i64 rawVector] memory state =
      match SourceAccountAuth.authorize state.auth account (.explicit values) with
      | .error error => { result := .error (authTrap error), memory, state }
      | .ok next => {
          result := .ok (some (.i64 Value.fromVoid))
          memory
          state := { state with auth := next } } := by
  cases auth : SourceAccountAuth.authorize state.auth account (.explicit values) <;>
    simp [invoke, operation, execute, readAddress_of_readAccount _ _ _ accountDecoded,
      vectorDecoded, authorizeAddress, authorize, auth, wrap,
      Bind.bind, Except.bind, Except.map, Except.mapError]

/-- Source-account `require_auth` (`a/0`). An empty frame traps as an internal
error. A different account, or the source with no matching grant, traps as an
invalid action and keeps the caller state. A matching grant returns void and
the consumed trackers. This is not a signature, nonce, or contract-address check. -/
theorem require_auth_source_account_vm (state : State) (memory : Option MemoryState)
    (rawAccount : Word) (account : GuestObjects.Account)
    (decoded : GuestObjects.readAccount state.objects rawAccount = .ok account) :
    invoke ⟨"a", "0", 0⟩ #[.i64 rawAccount] memory state =
      match (if state.auth.frames.isEmpty then .error .internalError
        else if account ≠ state.auth.source then .error .invalidAction
        else
          match SourceAccountAuth.consumeFirst
              (SourceAccountAuth.allowNewRoot state.auth.trackers)
              .current state.auth.trackers with
          | some trackers => .ok { state.auth with trackers }
          | none => .error .invalidAction :
          Except SourceAccountAuth.Error SourceAccountAuth.State) with
      | .error error => { result := .error (authTrap error), memory, state }
      | .ok next =>
        { result := .ok (some (.i64 Value.fromVoid)), memory,
          state := { state with auth := next } } := by
  rw [require_auth_wire state memory rawAccount account decoded]
  unfold SourceAccountAuth.authorize
  rfl

/-- Source-account `require_auth_for_args` (`a/_`). The decoded vector is the
whole argument list. Empty frames, the wrong account, and a missing grant trap
as on `a/0`; a matching grant returns void and the consumed trackers. -/
theorem require_auth_for_args_source_account_vm (state : State) (memory : Option MemoryState)
    (rawAccount rawVector : Word) (account : GuestObjects.Account) (values : List RuntimeVal)
    (accountDecoded : GuestObjects.readAccount state.objects rawAccount = .ok account)
    (vectorDecoded : GuestObjects.readVector state.objects rawVector = .ok values) :
    invoke ⟨"a", "_", 0⟩ #[.i64 rawAccount, .i64 rawVector] memory state =
      match (if state.auth.frames.isEmpty then .error .internalError
        else if account ≠ state.auth.source then .error .invalidAction
        else
          match SourceAccountAuth.consumeFirst
              (SourceAccountAuth.allowNewRoot state.auth.trackers)
              (.explicit values) state.auth.trackers with
          | some trackers => .ok { state.auth with trackers }
          | none => .error .invalidAction :
          Except SourceAccountAuth.Error SourceAccountAuth.State) with
      | .error error => { result := .error (authTrap error), memory, state }
      | .ok next =>
        { result := .ok (some (.i64 Value.fromVoid)), memory,
          state := { state with auth := next } } := by
  rw [require_auth_for_args_wire state memory rawAccount rawVector account values
    accountDecoded vectorDecoded]
  unfold SourceAccountAuth.authorize
  rfl

/-- `authorize_as_curr_contract` (`a/3`) registers invoker grants for the current
contract frame. It does not authorize the transaction source account. -/
theorem authorize_as_curr_contract_vm (state : State) (memory : Option MemoryState)
    (rawVector : Word) (entries : List RuntimeVal)
    (vectorDecoded : GuestObjects.readVector state.objects rawVector = .ok entries) :
    invoke ⟨"a", "3", 0⟩ #[.i64 rawVector] memory state =
      match InvokerAuth.decode entries with
      | .error trap => { result := .error trap, memory, state }
      | .ok grants =>
        match state.auth.addInvokerGrants grants with
        | .error error => { result := .error (authTrap error), memory, state }
        | .ok next =>
          { result := .ok (some (.i64 Value.fromVoid)), memory,
            state := { state with auth := next } } := by
  cases decodedGrants : InvokerAuth.decode entries with
  | error trap =>
    simp [invoke, operation, execute, vectorDecoded, decodedGrants, wrap, Bind.bind, Except.bind]
  | ok grants =>
    cases registered : state.auth.addInvokerGrants grants with
    | error err =>
      simp [invoke, operation, execute, vectorDecoded, decodedGrants, registered, wrap,
        Bind.bind, Except.bind, Except.mapError]
    | ok next =>
      simp [invoke, operation, execute, vectorDecoded, decodedGrants, registered, wrap,
        Bind.bind, Except.bind, Except.mapError, Pure.pure, Except.pure]

theorem require_auth_direct_invoker_wire (state : State) (memory : Option MemoryState)
    (rawAddress : Word) (current invoker : Auth.Invocation RuntimeVal)
    (ancestors : List (Auth.Invocation RuntimeVal))
    (frames : state.auth.frames = current :: invoker :: ancestors)
    (contractFrame : invoker.isContractCall = true)
    (decoded : GuestObjects.readAddress state.objects rawAddress = .ok (.contractAddress invoker.contract)) :
    invoke ⟨"a", "0", 0⟩ #[.i64 rawAddress] memory state =
      { result := .ok (some (.i64 Value.fromVoid)), memory, state } := by
  simp [invoke, operation, execute, decoded, authorizeAddress, SourceAccountAuth.authorizeContract,
    frames, contractFrame, wrap, Bind.bind, Except.bind, Except.map, Except.mapError]

theorem require_auth_for_args_direct_invoker_wire (state : State) (memory : Option MemoryState)
    (rawAddress rawVector : Word) (current invoker : Auth.Invocation RuntimeVal)
    (ancestors : List (Auth.Invocation RuntimeVal)) (values : List RuntimeVal)
    (frames : state.auth.frames = current :: invoker :: ancestors)
    (contractFrame : invoker.isContractCall = true)
    (decoded : GuestObjects.readAddress state.objects rawAddress = .ok (.contractAddress invoker.contract))
    (vectorDecoded : GuestObjects.readVector state.objects rawVector = .ok values) :
    invoke ⟨"a", "_", 0⟩ #[.i64 rawAddress, .i64 rawVector] memory state =
      { result := .ok (some (.i64 Value.fromVoid)), memory, state } := by
  simp [invoke, operation, execute, decoded, vectorDecoded, authorizeAddress, frames, wrap,
    SourceAccountAuth.authorizeContract, contractFrame, Bind.bind, Except.bind, Except.map, Except.mapError]

theorem require_auth_for_args_invalid_vector (state : State) (memory : Option MemoryState)
    (rawAddress rawVector : Word) (address : RuntimeVal) (trap : Trap)
    (decoded : GuestObjects.readAddress state.objects rawAddress = .ok address)
    (vectorRejected : GuestObjects.readVector state.objects rawVector = .error trap) :
    invoke ⟨"a", "_", 0⟩ #[.i64 rawAddress, .i64 rawVector] memory state =
      { result := .error trap, memory, state } := by
  simp [invoke, operation, execute, decoded, vectorRejected, wrap, Bind.bind, Except.bind]

theorem require_auth_contract_noninvoker_wire (state : State) (memory : Option MemoryState)
    (rawAddress : Word) (contractId : Auth.ContractId)
    (current invoker : Auth.Invocation RuntimeVal) (ancestors : List (Auth.Invocation RuntimeVal))
    (frames : state.auth.frames = current :: invoker :: ancestors)
    (decoded : GuestObjects.readAddress state.objects rawAddress = .ok (.contractAddress contractId))
    (different : invoker.contract ≠ contractId)
    (ungranted : InvokerAuth.consumeFirst current.contract contractId .current state.auth.invokerTrackers =
      none) :
    invoke ⟨"a", "0", 0⟩ #[.i64 rawAddress] memory state =
      { result := .error (authTrap .invalidAction), memory, state } := by
  simp [invoke, operation, execute, decoded, authorizeAddress, SourceAccountAuth.authorizeContract,
    frames, different, ungranted, wrap, contractAuthTrap, Bind.bind, Except.bind, Except.map,
    Except.mapError]

theorem require_auth_contract_grant_wire (state : State) (memory : Option MemoryState)
    (rawAddress : Word) (contractId : Auth.ContractId) (next : SourceAccountAuth.State)
    (decoded : GuestObjects.readAddress state.objects rawAddress = .ok (.contractAddress contractId))
    (authorized : SourceAccountAuth.authorizeContract state.auth contractId .current = .ok next) :
    invoke ⟨"a", "0", 0⟩ #[.i64 rawAddress] memory state =
      { result := .ok (some (.i64 Value.fromVoid)), memory, state := { state with auth := next } } := by
  simp [invoke, operation, execute, decoded, authorizeAddress, authorized, wrap, Bind.bind,
    Except.bind, Except.map, Except.mapError]

theorem require_auth_for_args_contract_grant_wire (state : State) (memory : Option MemoryState)
    (rawAddress rawVector : Word) (contractId : Auth.ContractId) (values : List RuntimeVal)
    (next : SourceAccountAuth.State)
    (decoded : GuestObjects.readAddress state.objects rawAddress = .ok (.contractAddress contractId))
    (vectorDecoded : GuestObjects.readVector state.objects rawVector = .ok values)
    (authorized : SourceAccountAuth.authorizeContract state.auth contractId (.explicit values) = .ok next) :
    invoke ⟨"a", "_", 0⟩ #[.i64 rawAddress, .i64 rawVector] memory state =
      { result := .ok (some (.i64 Value.fromVoid)), memory, state := { state with auth := next } } := by
  simp [invoke, operation, execute, decoded, vectorDecoded, authorizeAddress, authorized, wrap,
    Bind.bind, Except.bind, Except.map, Except.mapError]

theorem authorize_as_curr_contract_wire (state : State) (memory : Option MemoryState)
    (rawVector : Word) (entries : List RuntimeVal) (grants : List (Auth.Tree RuntimeVal))
    (next : SourceAccountAuth.State)
    (vectorDecoded : GuestObjects.readVector state.objects rawVector = .ok entries)
    (grantsDecoded : InvokerAuth.decode entries = .ok grants)
    (registered : state.auth.addInvokerGrants grants = .ok next) :
    invoke ⟨"a", "3", 0⟩ #[.i64 rawVector] memory state =
      { result := .ok (some (.i64 Value.fromVoid)), memory, state := { state with auth := next } } := by
  simp [invoke, operation, execute, vectorDecoded, grantsDecoded, registered, wrap, Bind.bind,
    Except.bind, Except.mapError, Pure.pure, Except.pure]

theorem authorize_as_curr_contract_invalid_entry (state : State) (memory : Option MemoryState)
    (rawVector : Word) (entries : List RuntimeVal) (trap : Trap)
    (vectorDecoded : GuestObjects.readVector state.objects rawVector = .ok entries)
    (rejected : InvokerAuth.decode entries = .error trap) :
    invoke ⟨"a", "3", 0⟩ #[.i64 rawVector] memory state =
      { result := .error trap, memory, state } := by
  simp [invoke, operation, execute, vectorDecoded, rejected, wrap, Bind.bind, Except.bind]

theorem vec_from_memory_wire (state : State) (memory : MemoryState)
    (position count : UInt32) (entries : List GuestObjects.VectorEntry)
    (read : GuestVector.readFromMemory state.objects (some memory)
      position.toNat count.toNat = .ok entries)
    (capacity : state.objects.size < 2^31) :
    invoke ⟨"v", "g", 0⟩ #[.i64 (Value.fromU32 position.toBitVec),
      .i64 (Value.fromU32 count.toBitVec)] (some memory) state =
      { result := .ok (some (.i64 (GuestObjects.reference state.objects.size 75))),
        memory := some memory, state := { state with objects := state.objects.push (.vector entries) } } := by
  simp [invoke, operation, execute, read, newObject, GuestObjects.alloc, GuestObjects.Object.tag,
    capacity, wrap, Bind.bind, Except.bind, Except.map]

end SorobanLean.Host.GuestAuth
