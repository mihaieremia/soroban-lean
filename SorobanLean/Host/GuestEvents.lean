import SorobanLean.Host.GuestInt256

namespace SorobanLean.Host.GuestEvents

open SorobanLean.Wasm
open GuestObjects (Table Word)

structure ContractEvent where
  contractId : BitVec 256
  topics : List RuntimeVal
  data : RuntimeVal
  isSystem : Bool := false
  deriving DecidableEq, Repr

abbrev Buffer := Array ContractEvent

def record (buffer : Buffer) (contractId : BitVec 256)
    (topics : List RuntimeVal) (data : RuntimeVal) : Buffer :=
  buffer.push { contractId, topics, data }

def recordSystem (buffer : Buffer) (contractId : BitVec 256)
    (topics : List RuntimeVal) (data : RuntimeVal) : Buffer :=
  buffer.push ⟨contractId, topics, data, true⟩

theorem record_order (buffer : Buffer) (contractId : BitVec 256)
    (topics : List RuntimeVal) (data : RuntimeVal) :
    (record buffer contractId topics data).toList =
      buffer.toList ++ [⟨contractId, topics, data, false⟩] := by
  simp [record]

private inductive Operation where
  | publish
  | diagnosticLog

private def operation (imported : Import) : Option Operation :=
  match imported.moduleName, imported.fieldName with
  | "x", "1" => some .publish
  | "x", "_" => some .diagnosticLog
  | _, _ => none

def supports (imported : Import) : Bool := (operation imported).isSome

def linkImport (wasm : Module) (imported : Import) : Except Trap Unit := do
  let some op := operation imported | throw .unsupportedImport
  let some signature := wasm.types[imported.typeIndex]? | throw .badIndex
  let arity := match op with
    | .publish => 2
    | .diagnosticLog => 4
  unless signature.params == Array.replicate arity .i64 && signature.result == some .i64 do
    throw .typeMismatch

private def execute (contractId : BitVec 256) (objects : Table) (events : Buffer) :
    Operation → List Wasm.Value → Except Trap Buffer
  | .publish, [.i64 topicsWire, .i64 dataWire] => do
    let topics ← GuestObjects.readVector objects topicsWire
    let data ← GuestInt256.decode objects dataWire
    return record events contractId topics data
  | .diagnosticLog, [.i64 msgPos, .i64 msgLen, .i64 valsPos, .i64 valsLen] => do
    let _ ← GuestObjects.readU32 msgPos
    let _ ← GuestObjects.readU32 msgLen
    let _ ← GuestObjects.readU32 valsPos
    let _ ← GuestObjects.readU32 valsLen
    -- Debug logs use the shadow budget. Their memory reads and diagnostics
    -- do not contribute to the public invocation result or event buffer.
    return events
  | _, _ => .error .typeMismatch

/-- Project the event imports onto the guest return value and public contract events. -/
def invoke (contractId : BitVec 256) (objects : Table) : VM.Host Buffer :=
  fun imported args memory events =>
    let result : Except Trap Buffer := match operation imported with
      | none => .error .unsupportedImport
      | some op => execute contractId objects events op args.toList
    match result with
    | .ok next => { result := .ok (some (.i64 Value.fromVoid)), memory, state := next }
    | .error error => { result := .error error, memory, state := events }

theorem publish_wire (contractId : BitVec 256) (objects : Table) (events : Buffer)
    (memory : Option MemoryState) (topicsWire dataWire : Word)
    (topics : List RuntimeVal) (data : RuntimeVal)
    (readTopics : GuestObjects.readVector objects topicsWire = .ok topics)
    (readData : GuestInt256.decode objects dataWire = .ok data) :
    invoke contractId objects ⟨"x", "1", 0⟩ #[.i64 topicsWire, .i64 dataWire] memory events =
      { result := .ok (some (.i64 Value.fromVoid)), memory
        state := record events contractId topics data } := by
  simp [invoke, operation, execute, readTopics, readData, Bind.bind, Except.bind] <;> rfl

theorem failed_topics_keeps_events (contractId : BitVec 256) (objects : Table) (events : Buffer)
    (memory : Option MemoryState) (topicsWire dataWire : Word) (trap : Trap)
    (readTopics : GuestObjects.readVector objects topicsWire = .error trap) :
    invoke contractId objects ⟨"x", "1", 0⟩ #[.i64 topicsWire, .i64 dataWire] memory events =
      { result := .error trap, memory, state := events } := by
  simp [invoke, operation, execute, readTopics, Bind.bind, Except.bind] <;> rfl

theorem failed_data_keeps_events (contractId : BitVec 256) (objects : Table) (events : Buffer)
    (memory : Option MemoryState) (topicsWire dataWire : Word) (topics : List RuntimeVal)
    (trap : Trap) (readTopics : GuestObjects.readVector objects topicsWire = .ok topics)
    (readData : GuestInt256.decode objects dataWire = .error trap) :
    invoke contractId objects ⟨"x", "1", 0⟩ #[.i64 topicsWire, .i64 dataWire] memory events =
      { result := .error trap, memory, state := events } := by
  simp [invoke, operation, execute, readTopics, readData, Bind.bind, Except.bind] <;> rfl

theorem log_public_noop (contractId : BitVec 256) (objects : Table) (events : Buffer)
    (memory : Option MemoryState) (msgPos msgLen valsPos valsLen : Word)
    (msgPosVal msgLenVal valsPosVal valsLenVal : BitVec 32)
    (readMsgPos : GuestObjects.readU32 msgPos = .ok msgPosVal)
    (readMsgLen : GuestObjects.readU32 msgLen = .ok msgLenVal)
    (readValsPos : GuestObjects.readU32 valsPos = .ok valsPosVal)
    (readValsLen : GuestObjects.readU32 valsLen = .ok valsLenVal) :
    invoke contractId objects ⟨"x", "_", 0⟩
      #[.i64 msgPos, .i64 msgLen, .i64 valsPos, .i64 valsLen] memory events =
      { result := .ok (some (.i64 Value.fromVoid)), memory, state := events } := by
  simp [invoke, operation, execute, readMsgPos, readMsgLen, readValsPos, readValsLen,
    Bind.bind, Except.bind] <;> rfl

/-- `x/_` checks the four length words and drops the message. The public event buffer is unchanged. -/
theorem diagnostic_log_drops_message (contractId : BitVec 256) (objects : Table) (events : Buffer)
    (memory : Option MemoryState) (msgPos msgLen valsPos valsLen : Word) :
    (invoke contractId objects ⟨"x", "_", 0⟩
      #[.i64 msgPos, .i64 msgLen, .i64 valsPos, .i64 valsLen] memory events).state = events := by
  cases r1 : GuestObjects.readU32 msgPos with
  | error _ =>
    simp [invoke, operation, execute, r1, Bind.bind, Except.bind]
  | ok _ =>
    cases r2 : GuestObjects.readU32 msgLen with
    | error _ =>
      simp [invoke, operation, execute, r1, r2, Bind.bind, Except.bind]
    | ok _ =>
      cases r3 : GuestObjects.readU32 valsPos with
      | error _ =>
        simp [invoke, operation, execute, r1, r2, r3, Bind.bind, Except.bind]
      | ok _ =>
        cases r4 : GuestObjects.readU32 valsLen with
        | error _ =>
          simp [invoke, operation, execute, r1, r2, r3, r4, Bind.bind, Except.bind]
        | ok _ =>
          simp [invoke, operation, execute, r1, r2, r3, r4, Bind.bind, Except.bind,
            Pure.pure, Except.pure]

theorem diagnostic_log_bad_argument (contractId : BitVec 256) (objects : Table) (events : Buffer)
    (memory : Option MemoryState) (msgPos msgLen valsPos valsLen : Word) (trap : Trap)
    (bad : GuestObjects.readU32 msgPos = .error trap) :
    invoke contractId objects ⟨"x", "_", 0⟩
      #[.i64 msgPos, .i64 msgLen, .i64 valsPos, .i64 valsLen] memory events =
      { result := .error trap, memory, state := events } := by
  simp [invoke, operation, execute, bad, Bind.bind, Except.bind]

end SorobanLean.Host.GuestEvents
