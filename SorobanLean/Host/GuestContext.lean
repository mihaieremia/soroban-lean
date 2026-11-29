import SorobanLean.Host.GuestInt256
import SorobanLean.Host.LedgerContext

namespace SorobanLean.Host.GuestContext

open SorobanLean.Wasm

inductive Operation where
  | ledgerVersion | ledgerSequence | ledgerTimestamp | ledgerNetworkId
  | currentContractAddress | maxLiveUntilLedger | dummy
  deriving DecidableEq

def operation (imported : Import) : Option Operation :=
  match imported.moduleName, imported.fieldName with
  | "x", "2" => some .ledgerVersion
  | "x", "3" => some .ledgerSequence
  | "x", "4" => some .ledgerTimestamp
  | "x", "6" => some .ledgerNetworkId
  | "x", "7" => some .currentContractAddress
  | "x", "8" => some .maxLiveUntilLedger
  | "t", "_" => some .dummy
  | _, _ => none

def supports (imported : Import) : Bool := (operation imported).isSome

def linkImport (wasm : Module) (imported : Import) : Except Trap Unit := do
  unless supports imported do throw .unsupportedImport
  let some signature := wasm.types[imported.typeIndex]? | throw .badIndex
  unless signature.params.isEmpty && signature.result == some .i64 do throw .typeMismatch

def read (info : Option LedgerContext.Info) (contractId : Option (BitVec 256)) :
    Operation → Except LedgerContext.Error RuntimeVal
  | .ledgerVersion => (LedgerContext.getLedgerVersion info).map .u32
  | .ledgerSequence => (LedgerContext.getLedgerSequence info).map .u32
  | .ledgerTimestamp => (LedgerContext.getLedgerTimestamp info).map .u64
  | .ledgerNetworkId => (LedgerContext.getLedgerNetworkId info).map .bytes
  | .currentContractAddress =>
    (LedgerContext.getCurrentContractAddress contractId).map fun addr =>
      .contractAddress addr.contractId
  | .maxLiveUntilLedger => (LedgerContext.getMaxLiveUntilLedger info).map .u32
  | .dummy => .ok .void

def errorTrap : LedgerContext.Error → Trap
  | .internalError => .hostError 2 7

private def execute (info : Option LedgerContext.Info) (contractId : Option (BitVec 256))
    (imported : Import) (args : Array Wasm.Value) (table : GuestObjects.Table) :
    Except Trap (GuestObjects.Word × GuestObjects.Table) := do
  let some op := operation imported | throw .unsupportedImport
  unless args.isEmpty do throw .typeMismatch
  let value ← (read info contractId op).mapError errorTrap
  GuestInt256.encode table value

def invoke (info : Option LedgerContext.Info) (contractId : Option (BitVec 256)) :
    VM.Host GuestObjects.Table := fun imported args memory table =>
  match execute info contractId imported args table with
  | .ok (wire, next) => { result := .ok (some (.i64 wire)), memory, state := next }
  | .error trap => { result := .error trap, memory, state := table }

theorem invoke_success (info : Option LedgerContext.Info) (contractId : Option (BitVec 256))
    (imported : Import) (op : Operation) (memory : Option MemoryState)
    (table next : GuestObjects.Table) (value : RuntimeVal) (wire : GuestObjects.Word)
    (selected : operation imported = some op) (resolved : read info contractId op = .ok value)
    (encoded : GuestInt256.encode table value = .ok (wire, next)) :
    invoke info contractId imported #[] memory table =
      { result := .ok (some (.i64 wire)), memory, state := next } := by
  simp [invoke, execute, selected, resolved, encoded, Bind.bind, Except.bind, Except.mapError]

theorem invoke_read_error (info : Option LedgerContext.Info) (contractId : Option (BitVec 256))
    (imported : Import) (op : Operation) (memory : Option MemoryState)
    (table : GuestObjects.Table) (error : LedgerContext.Error)
    (selected : operation imported = some op) (failed : read info contractId op = .error error) :
    invoke info contractId imported #[] memory table =
      { result := .error (errorTrap error), memory, state := table } := by
  simp [invoke, execute, selected, failed, Bind.bind, Except.bind, Except.mapError]

theorem invoke_preserves_memory (info : Option LedgerContext.Info) (contractId : Option (BitVec 256))
    (imported : Import) (args : Array Wasm.Value) (memory : Option MemoryState)
    (table : GuestObjects.Table) :
    (invoke info contractId imported args memory table).memory = memory := by
  unfold invoke
  split <;> rfl

theorem ledger_version_wire (info : Option LedgerContext.Info) (contractId : Option (BitVec 256))
    (memory : Option MemoryState) (table : GuestObjects.Table) :
    invoke info contractId ⟨"x", "2", 0⟩ #[] memory table =
      { result := ((LedgerContext.getLedgerVersion info).mapError errorTrap).map
          (fun bits => some (.i64 (Value.fromU32 bits))),
        memory, state := table } := by
  cases info <;> rfl

theorem ledger_sequence_wire (info : Option LedgerContext.Info) (contractId : Option (BitVec 256))
    (memory : Option MemoryState) (table : GuestObjects.Table) :
    invoke info contractId ⟨"x", "3", 0⟩ #[] memory table =
      { result := ((LedgerContext.getLedgerSequence info).mapError errorTrap).map
          (fun bits => some (.i64 (Value.fromU32 bits))),
        memory, state := table } := by
  cases info <;> rfl

theorem ledger_timestamp_wire (info : Option LedgerContext.Info)
    (contractId : Option (BitVec 256)) (memory : Option MemoryState) (table : GuestObjects.Table) :
    invoke info contractId ⟨"x", "4", 0⟩ #[] memory table =
      match (LedgerContext.getLedgerTimestamp info |>.mapError errorTrap).bind
          (fun bits => GuestObjects.encode table (.u64 bits)) with
      | .ok (wire, next) => { result := .ok (some (.i64 wire)), memory, state := next }
      | .error trap => { result := .error trap, memory, state := table } := by
  cases info <;> rfl

theorem ledger_network_id_wire (info : Option LedgerContext.Info)
    (contractId : Option (BitVec 256)) (memory : Option MemoryState) (table : GuestObjects.Table) :
    invoke info contractId ⟨"x", "6", 0⟩ #[] memory table =
      match (LedgerContext.getLedgerNetworkId info |>.mapError errorTrap).bind
          (fun bytes => GuestObjects.alloc table (.bytes bytes)) with
      | .ok (wire, next) => { result := .ok (some (.i64 wire)), memory, state := next }
      | .error trap => { result := .error trap, memory, state := table } := by
  cases info <;> rfl

theorem max_live_until_ledger_wire (info : Option LedgerContext.Info)
    (contractId : Option (BitVec 256)) (memory : Option MemoryState) (table : GuestObjects.Table) :
    invoke info contractId ⟨"x", "8", 0⟩ #[] memory table =
      { result := ((LedgerContext.getMaxLiveUntilLedger info).mapError errorTrap).map
          (fun bits => some (.i64 (Value.fromU32 bits))),
        memory, state := table } := by
  cases response : LedgerContext.getMaxLiveUntilLedger info <;>
    simp [invoke, execute, operation, read, response, Bind.bind, Except.bind, Except.mapError,
      Except.map, GuestInt256.encode]

theorem dummy_wire (info : Option LedgerContext.Info) (contractId : Option (BitVec 256))
    (memory : Option MemoryState) (table : GuestObjects.Table) :
    invoke info contractId ⟨"t", "_", 0⟩ #[] memory table =
      { result := .ok (some (.i64 Value.fromVoid)), memory, state := table } := rfl

/-!
Pinned ledger getters. Each theorem names one import. The ledger value is the
caller-supplied `LedgerContext.Info`; the contract id for `x/7` is likewise an
argument of `invoke`. Neither is loaded from a host snapshot. A missing record
is the caller passing `none`, which is `internalError`. Metering is outside.
-/

theorem ledger_version_vm (info : LedgerContext.Info)
    (memory : Option MemoryState) (table : GuestObjects.Table) :
    ∀ contractId, invoke (some info) contractId ⟨"x", "2", 0⟩ #[] memory table =
      { result := .ok (some (.i64 (Value.fromU32 info.protocolVersion))),
        memory, state := table } := by
  intro contractId
  rfl

theorem ledger_sequence_vm (info : LedgerContext.Info)
    (memory : Option MemoryState) (table : GuestObjects.Table) :
    ∀ contractId, invoke (some info) contractId ⟨"x", "3", 0⟩ #[] memory table =
      { result := .ok (some (.i64 (Value.fromU32 info.sequence))),
        memory, state := table } := by
  intro contractId
  rfl

theorem ledger_timestamp_vm (info : LedgerContext.Info)
    (memory : Option MemoryState) (table : GuestObjects.Table) :
    ∀ contractId, invoke (some info) contractId ⟨"x", "4", 0⟩ #[] memory table =
      match GuestObjects.encode table (.u64 info.timestamp) with
      | .ok (wire, next) => { result := .ok (some (.i64 wire)), memory, state := next }
      | .error trap => { result := .error trap, memory, state := table } := by
  intro contractId
  rfl

theorem ledger_network_id_vm (info : LedgerContext.Info)
    (memory : Option MemoryState) (table : GuestObjects.Table) :
    ∀ contractId, invoke (some info) contractId ⟨"x", "6", 0⟩ #[] memory table =
      match GuestObjects.alloc table (.bytes ⟨info.networkId.toArray⟩) with
      | .ok (wire, next) => { result := .ok (some (.i64 wire)), memory, state := next }
      | .error trap => { result := .error trap, memory, state := table } := by
  intro contractId
  rfl

theorem max_live_until_ledger_vm (info : LedgerContext.Info)
    (memory : Option MemoryState) (table : GuestObjects.Table) :
    ∀ contractId, invoke (some info) contractId ⟨"x", "8", 0⟩ #[] memory table =
      match LedgerContext.checkedLiveUntilLedger info.sequence info.maxEntryTtl with
      | some deadline =>
        { result := .ok (some (.i64 (Value.fromU32 deadline))), memory, state := table }
      | none =>
        { result := .error (errorTrap .internalError), memory, state := table } := by
  intro contractId
  cases checked : LedgerContext.checkedLiveUntilLedger info.sequence info.maxEntryTtl with
  | some deadline =>
    have host : LedgerContext.getMaxLiveUntilLedger (some info) = .ok deadline := by
      simp [LedgerContext.getMaxLiveUntilLedger, checked]
    simp [invoke, execute, operation, read, host, Bind.bind, Except.bind, Except.mapError,
      Except.map, GuestInt256.encode]
  | none =>
    have host : LedgerContext.getMaxLiveUntilLedger (some info) = .error .internalError := by
      simp [LedgerContext.getMaxLiveUntilLedger, checked]
    simp [invoke, execute, operation, read, host, Bind.bind, Except.bind, Except.map, Except.mapError]

theorem current_contract_address_vm (contractId : BitVec 256)
    (memory : Option MemoryState) (table : GuestObjects.Table)
    (capacity : table.size < 2^31) :
    ∀ info, invoke info (some contractId) ⟨"x", "7", 0⟩ #[] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 77))),
        memory, state := table.push (.contractAddress contractId) } := by
  intro info
  simp [invoke, execute, operation, read, LedgerContext.current_contract_address, Except.map,
    Bind.bind, Except.bind, Except.mapError, GuestInt256.encode, GuestObjects.alloc, capacity,
    GuestObjects.Object.tag]

theorem current_contract_address_missing (memory : Option MemoryState)
    (table : GuestObjects.Table) :
    ∀ info, invoke info none ⟨"x", "7", 0⟩ #[] memory table =
      { result := .error (errorTrap .internalError), memory, state := table } := by
  intro info
  rfl

end SorobanLean.Host.GuestContext
