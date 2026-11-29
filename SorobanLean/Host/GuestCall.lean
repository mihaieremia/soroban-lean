import SorobanLean.Host.GuestSymbol

namespace SorobanLean.Host.GuestCall

open SorobanLean.Wasm
open GuestObjects (Table Word canonicalObjectWord)

structure Request where
  contractId : BitVec 256
  functionName : String
  args : List RuntimeVal
  deriving Repr

inductive Operation where
  | call
  | tryCall

/-- The released Soroban environment exports call and try_call as d/_ and d/0. -/
def operation (imported : Import) : Option Operation :=
  match imported.moduleName, imported.fieldName with
  | "d", "_" => some .call
  | "d", "0" => some .tryCall
  | _, _ => none

def supports (imported : Import) : Bool := (operation imported).isSome

def linkImport (wasm : Module) (imported : Import) : Except Trap Unit := do
  unless supports imported do throw .unsupportedImport
  let some signature := wasm.types[imported.typeIndex]? | throw .badIndex
  unless signature.params == #[.i64, .i64, .i64] && signature.result == some .i64 do
    throw .typeMismatch

def decodeRequest (table : Table) : List Wasm.Value → Except Trap Request
  | [.i64 address, .i64 symbol, .i64 argVector] => do
    let target ← GuestObjects.readAddress table (canonicalObjectWord address)
    let symbolWire := if Value.rawTag symbol = SymbolCodec.smallTag then symbol
      else canonicalObjectWord symbol
    let symbolBytes ← GuestSymbol.readSymbol table symbolWire
    let args ← GuestObjects.readVector table (canonicalObjectWord argVector)
    let .contractAddress contractId := target | throw (.hostError 4 2)
    let some functionName := String.fromUTF8? symbolBytes | throw SymbolCodec.invalidInput
    return ⟨contractId, functionName, args⟩
  | _ => .error .typeMismatch

def invalidAction : Trap := .hostError 2 6

/-- The host keeps contract codes and exposes a single system error for recovery.
Fuel and resource exhaustion model Budget/ExceededLimit. Unsupported features and
invalid modules mark evaluator failures that must propagate to the enclosing call. -/
def recoveryCode : Trap → Option ScError
  | .hostError kind code =>
    if kind = 0 then some ⟨0, code⟩
    else if code = 7 ∨ (code = 5 ∧ (kind = 3 ∨ kind = 7)) then none
    else some ⟨2, 6⟩
  | .outOfFuel | .resourceLimit | .unsupportedImport | .unsupportedInstruction
  | .unsupportedValue | .invalidModule => none
  | _ => some ⟨2, 6⟩

private def errorReply (memory : Option MemoryState) (state : σ) (trap : Trap) : VM.HostReply σ :=
  { result := .error trap, memory, state }

private def recover (operation : Operation) (memory : Option MemoryState) (state : σ)
    (trap : Trap) : VM.HostReply σ :=
  match operation with
  | .call => errorReply memory state trap
  | .tryCall =>
    match recoveryCode trap with
    | none => errorReply memory state trap
    | some error => { result := .ok (some (.i64 (GuestError.word error))), memory, state }

/-- Resolve the external invocation and reject unsuccessful child frame returns. -/
def runRequest (run : Request → σ → Except Trap (RuntimeVal × σ)) (request : Request)
    (state : σ) : Except Trap (RuntimeVal × σ) := do
  if request.functionName.startsWith "__" then throw invalidAction
  let (result, next) ← run request state
  return (← GuestError.checkReturn result, next)

private def invokeWith (objects : σ → Table) (setObjects : σ → Table → σ)
    (run : Request → σ → Except Trap RuntimeVal × σ) : VM.Host σ :=
  fun imported args memory state =>
    match operation imported with
    | none => errorReply memory state .unsupportedImport
    | some op =>
      match decodeRequest (objects state) args.toList with
      | .error trap => errorReply memory state trap
      | .ok request =>
        match run request state with
        | (.error trap, next) => recover op memory next trap
        | (.ok result, next) =>
          match GuestInt256.encode (objects state) result with
          | .error trap => errorReply memory state trap
          | .ok (wire, table) =>
            { result := .ok (some (.i64 wire)), memory, state := setObjects next table }

/-- Adapt a child evaluator whose failure always restores the entire caller state. -/
def invoke (objects : σ → Table) (setObjects : σ → Table → σ)
    (run : Request → σ → Except Trap (RuntimeVal × σ)) : VM.Host σ :=
  invokeWith objects setObjects fun request state =>
    match runRequest run request state with
    | .error trap => (.error trap, state)
    | .ok (result, next) => (.ok result, next)

/-- The child evaluator returns the caller state after rollback on failure. -/
def invokeKeepingState (objects : σ → Table) (setObjects : σ → Table → σ)
    (run : Request → σ → Except Trap RuntimeVal × σ) : VM.Host σ :=
  invokeWith objects setObjects fun request state =>
    if request.functionName.startsWith "__" then (.error invalidAction, state)
    else
      match run request state with
      | (.error trap, next) => (.error trap, next)
      | (.ok result, next) =>
        match GuestError.checkReturn result with
        | .error trap => (.error trap, state)
        | .ok value => (.ok value, next)

-- Use this equation after the import operands have been decoded. The two
-- error cases have different states: a child trap carries the child's rollback
-- state, while errors interpreting a return carry the original caller state.
theorem call_public_request (objects : σ → Table) (setObjects : σ → Table → σ)
    (run : Request → σ → Except Trap RuntimeVal × σ) (args : Array Wasm.Value)
    (memory : Option MemoryState) (state : σ) (request : Request)
    (decoded : decodeRequest (objects state) args.toList = .ok request)
    (publicName : request.functionName.startsWith "__" = false) :
    invokeKeepingState objects setObjects run ⟨"d", "_", index⟩ args memory state =
      match run request state with
      | (.error trap, next) => ⟨.error trap, memory, next⟩
      | (.ok result, next) =>
        match (GuestError.checkReturn result).bind (GuestInt256.encode (objects state)) with
        | .error trap => ⟨.error trap, memory, state⟩
        | .ok (wire, table) => ⟨.ok (some (.i64 wire)), memory, setObjects next table⟩ := by
  simp only [invokeKeepingState, invokeWith, operation, decoded, publicName, Bool.false_eq_true,
    ↓reduceIte]
  obtain ⟨result, next⟩ := run request state
  cases result with
  | error _ => rfl
  | ok result =>
    cases checked : GuestError.checkReturn result <;>
      simp [checked, recover, errorReply, Except.bind]

theorem try_call_keeps_rolled_back_state (objects : σ → Table) (setObjects : σ → Table → σ)
    (run : Request → σ → Except Trap RuntimeVal × σ) (args : Array Wasm.Value)
    (memory : Option MemoryState) (state next : σ) (request : Request) (trap : Trap)
    (error : ScError) (decoded : decodeRequest (objects state) args.toList = .ok request)
    (external : request.functionName.startsWith "__" = false)
    (failed : run request state = (.error trap, next)) (recovered : recoveryCode trap = some error) :
    invokeKeepingState objects setObjects run ⟨"d", "0", index⟩ args memory state =
      { result := .ok (some (.i64 (GuestError.word error))), memory, state := next } := by
  simp [invokeKeepingState, invokeWith, operation, decoded, external, failed, recover, recovered]

theorem input_failure (objects : σ → Table) (setObjects : σ → Table → σ)
    (run : Request → σ → Except Trap (RuntimeVal × σ)) (imported : Import)
    (op : Operation) (args : Array Wasm.Value) (memory : Option MemoryState) (state : σ)
    (trap : Trap) (linked : operation imported = some op)
    (decoded : decodeRequest (objects state) args.toList = .error trap) :
    invoke objects setObjects run imported args memory state =
      { result := .error trap, memory, state } := by
  simp [invoke, invokeWith, linked, decoded, errorReply]

theorem invocation_success (objects : σ → Table) (setObjects : σ → Table → σ)
    (run : Request → σ → Except Trap (RuntimeVal × σ)) (imported : Import)
    (op : Operation) (args : Array Wasm.Value) (memory : Option MemoryState) (state next : σ)
    (request : Request) (result : RuntimeVal) (wire : Word) (table : Table)
    (linked : operation imported = some op)
    (decoded : decodeRequest (objects state) args.toList = .ok request)
    (returned : runRequest run request state = .ok (result, next))
    (encoded : GuestInt256.encode (objects state) result = .ok (wire, table)) :
    invoke objects setObjects run imported args memory state =
      { result := .ok (some (.i64 wire)), memory, state := setObjects next table } := by
  simp [invoke, invokeWith, linked, decoded, returned, encoded]

theorem call_failure (objects : σ → Table) (setObjects : σ → Table → σ)
    (run : Request → σ → Except Trap (RuntimeVal × σ))
    (args : Array Wasm.Value) (memory : Option MemoryState) (state : σ)
    (request : Request) (trap : Trap)
    (decoded : decodeRequest (objects state) args.toList = .ok request)
    (failed : runRequest run request state = .error trap) :
    invoke objects setObjects run ⟨"d", "_", index⟩ args memory state =
      { result := .error trap, memory, state } := by
  simp [invoke, invokeWith, operation, decoded, failed, recover, errorReply]

theorem try_call_unrecoverable (objects : σ → Table) (setObjects : σ → Table → σ)
    (run : Request → σ → Except Trap (RuntimeVal × σ))
    (args : Array Wasm.Value) (memory : Option MemoryState) (state : σ)
    (request : Request) (trap : Trap)
    (decoded : decodeRequest (objects state) args.toList = .ok request)
    (failed : runRequest run request state = .error trap)
    (fatal : recoveryCode trap = none) :
    invoke objects setObjects run ⟨"d", "0", index⟩ args memory state =
      { result := .error trap, memory, state } := by
  simp [invoke, invokeWith, operation, decoded, failed, recover, fatal, errorReply]

theorem try_call_recoverable (objects : σ → Table) (setObjects : σ → Table → σ)
    (run : Request → σ → Except Trap (RuntimeVal × σ))
    (args : Array Wasm.Value) (memory : Option MemoryState) (state : σ)
    (request : Request) (trap : Trap) (error : ScError)
    (decoded : decodeRequest (objects state) args.toList = .ok request)
    (failed : runRequest run request state = .error trap)
    (recovered : recoveryCode trap = some error) :
    invoke objects setObjects run ⟨"d", "0", index⟩ args memory state =
      { result := .ok (some (.i64 (GuestError.word error))), memory, state } := by
  simp [invoke, invokeWith, operation, decoded, failed, recover, recovered]

@[simp] theorem recovery_contract (code : UInt32) :
    recoveryCode (.hostError 0 code) = some ⟨0, code⟩ := rfl

theorem recovery_system (kind code : UInt32) (system : kind ≠ 0) (internal : code ≠ 7)
    (withinLimit : code ≠ 5 ∨ (kind ≠ 3 ∧ kind ≠ 7)) :
    recoveryCode (.hostError kind code) = some ⟨2, 6⟩ := by
  have recoverable : ¬ (code = 7 ∨ (code = 5 ∧ (kind = 3 ∨ kind = 7))) := by
    intro fatal
    rcases fatal with hostInternal | ⟨exceeded, domain⟩
    · exact internal hostInternal
    · rcases withinLimit with noLimit | ⟨noStorage, noBudget⟩
      · exact noLimit exceeded
      · exact domain.elim noStorage noBudget
  change (if kind = 0 then some (ScError.mk 0 code) else
    if code = 7 ∨ (code = 5 ∧ (kind = 3 ∨ kind = 7)) then none else some (ScError.mk 2 6)) = _
  rw [ite_eq_right system, ite_eq_right recoverable]

theorem recovery_internal (kind : UInt32) (system : kind ≠ 0) :
    recoveryCode (.hostError kind 7) = none := by
  change (if kind = 0 then some (ScError.mk 0 7) else
    if (7 : UInt32) = 7 ∨ ((7 : UInt32) = 5 ∧ (kind = 3 ∨ kind = 7))
    then none else some (ScError.mk 2 6)) = _
  rw [ite_eq_right system, ite_eq_left (Or.inl rfl)]

@[simp] theorem recovery_storage_limit : recoveryCode (.hostError 3 5) = none := rfl

@[simp] theorem recovery_budget_limit : recoveryCode (.hostError 7 5) = none := rfl

theorem decode_request (table : Table) (address symbol argVector : Word)
    (contractId : BitVec 256) (name : String) (symbolBytes : ByteArray) (args : List RuntimeVal)
    (target : GuestObjects.readAddress table (canonicalObjectWord address) =
      .ok (.contractAddress contractId))
    (function : GuestSymbol.readSymbol table
      (if Value.rawTag symbol = SymbolCodec.smallTag then symbol else canonicalObjectWord symbol) =
      .ok symbolBytes)
    (utf8 : String.fromUTF8? symbolBytes = some name)
    (arguments : GuestObjects.readVector table (canonicalObjectWord argVector) = .ok args) :
    decodeRequest table [.i64 address, .i64 symbol, .i64 argVector] = .ok ⟨contractId, name, args⟩ := by
  simp [decodeRequest, target, function, utf8, arguments, Bind.bind, Except.bind,
    Pure.pure, Except.pure]

theorem reserved_function (run : Request → σ → Except Trap (RuntimeVal × σ)) (request : Request)
    (state : σ) (reserved : request.functionName.startsWith "__" = true) :
    runRequest run request state = .error invalidAction := by
  simp [runRequest, reserved, Bind.bind, Except.bind]
  rfl

theorem returned_error (run : Request → σ → Except Trap (RuntimeVal × σ)) (request : Request)
    (state next : σ) (code : UInt32) (external : request.functionName.startsWith "__" = false)
    (returned : run request state = .ok (.error ⟨0, code⟩, next)) :
    runRequest run request state = .error (.hostError 0 code) := by
  simp [runRequest, external, returned, Bind.bind, Except.bind]

theorem output_failure (objects : σ → Table) (setObjects : σ → Table → σ)
    (run : Request → σ → Except Trap (RuntimeVal × σ)) (imported : Import)
    (op : Operation) (args : Array Wasm.Value) (memory : Option MemoryState) (state next : σ)
    (request : Request) (result : RuntimeVal) (trap : Trap)
    (linked : operation imported = some op)
    (decoded : decodeRequest (objects state) args.toList = .ok request)
    (returned : runRequest run request state = .ok (result, next))
    (encoded : GuestInt256.encode (objects state) result = .error trap) :
    invoke objects setObjects run imported args memory state =
      { result := .error trap, memory, state } := by
  simp [invoke, invokeWith, linked, decoded, returned, encoded, errorReply]

end SorobanLean.Host.GuestCall
