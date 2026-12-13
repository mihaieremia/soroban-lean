import SorobanLean.Host.RestoredFrame

namespace RestoredFrameTests

open SorobanLean.Host SorobanLean.Host.RestoredFrame

def ctx : LedgerState.Context :=
  { storage := ⟨1, fun _ => some .readWrite, 105, 129⟩
    ttlContext := ⟨(), fun _ => some .readWrite, 105, 129⟩
    time := ⟨100, 200⟩
    source := 4 }

def initial : LedgerState.State :=
  { store := fun s => match s.contract, s.durability, s.key with
      | 1, .persistent, .u32 2 => some ⟨.u32 3, some 99⟩
      | 1, .temporary, .u32 1 => some ⟨.u32 42, some 99⟩
      | _, _, _ => none
    auth := SourceAccountAuth.State.start 4 ⟨1, "start", []⟩ []
    contractTtl := fun slot => match slot.key with
      | .instance 1 => some ⟨.instance (.wasm 22), some 80⟩
      | .code 22 => some ⟨.wasmCode, some 100⟩
      | _ => none
    events := #[] }

theorem ledger_boundary :
    prepareEntry 100 30 .temporary (some ⟨42, some 100⟩) =
      .ok ⟨some ⟨42, some 100⟩, false⟩ := rfl

theorem missing_deadline :
    prepareEntry 100 30 .persistent (some ⟨42, none⟩) = .error (.hostError 3 7) := rfl

theorem zero_minimum :
    prepareEntry 100 0 .persistent (some ⟨42, some 99⟩) =
      .ok ⟨some ⟨42, some 100⟩, true⟩ := rfl

theorem overflow_skips_body :
    runTx ctx initial 4294967295 [] (pure (.error ⟨0, 7⟩)) =
      (.error (.hostError 3 7), initial) := rfl

theorem implicit_instance_restore :
    let (result, s) := runTx ctx initial 30 [] (pure .void)
    result = .ok .void ∧
    s.contractTtl (ContractTtl.slot (.instance 1)) = some ⟨.instance (.wasm 22), some 129⟩ :=
  ⟨rfl, rfl⟩

theorem restored_then_extended :
    let (result, s) := runTx ctx initial 30 [(.contract (.code 22), .readOnly)]
      (FrameTtl.extend (.contract 1 .both (.threshold 29 60)) *> pure .void)
    result = .ok .void ∧
    s.contractTtl (ContractTtl.slot (.instance 1)) = some ⟨.instance (.wasm 22), some 160⟩ ∧
    s.contractTtl (ContractTtl.slot (.code 22)) = some ⟨.wasmCode, some 160⟩ :=
  ⟨rfl, rfl, rfl⟩

theorem rollback_before_restore :
    runTx ctx initial 30 [] (pure (.error ⟨0, 7⟩)) =
      (.error (.contractError 7), LedgerState.rollbackChild initial initial) := rfl

theorem omitted_slot_inaccessible :
    runTx ctx initial 30 [] (StorageFrame.getContractData .persistent (.u32 2)) =
      (.error (.hostError 3 5), LedgerState.rollbackChild initial initial) := rfl

def temporary : DataSlot := ⟨1, .temporary, .u32 1⟩
def persistent : DataSlot := ⟨1, .persistent, .u32 2⟩

def prepared (slot : DataSlot) (entry : Option (Storage.Entry RuntimeVal)) (restored : Bool) : Snapshot :=
  let store := Storage.updateSlot (LedgerState.projectStorage initial.contractTtl initial.store) slot entry
  let refs := Storage.updateSlot initial.contractTtl (ContractTtl.slot (.instance 1))
    (some ⟨.instance (.wasm 22), some 129⟩)
  let state := {initial with store, contractTtl := LedgerState.projectReferences store refs}
  let before := record {state := initial} initial (.contract (.instance 1)) .readOnly true
  record before state (.data slot) .readOnly restored

theorem temporary_view :
    prepare ctx initial 30 [(.data temporary, .readOnly)] =
      .ok (prepared temporary none false) := rfl

theorem persistent_view :
    prepare ctx initial 30 [(.data persistent, .readOnly)] =
      .ok (prepared persistent (some ⟨.u32 3, some 129⟩) true) := rfl

theorem temporary_invisible :
    (runTx ctx initial 30 [(.data temporary, .readOnly)] (do
      let visible ← StorageFrame.hasContractData .temporary (.u32 1)
      return .bool visible)).1 = .ok (.bool false) := by
  rw [runTx, temporary_view]
  simp [StorageFrame.finish, StorageFrame.hasContractData, LedgerState.runTx, ExceptT.run,
    Storage.hasContractData, Storage.valueAt, LedgerState.projectStorage, LedgerState.refOfSlot,
    Storage.enforce, Storage.Access.permits, Storage.Context.slot, Snapshot.context, prepared,
    record, dataKey, temporary, ctx, Bind.bind, ReaderT.bind, StateT.bind, Except.bind, Dispatch.Action.bind]
  rfl

theorem persistent_payload :
    (runTx ctx initial 30 [(.data persistent, .readOnly)]
      (StorageFrame.getContractData .persistent (.u32 2))).1 = .ok (.u32 3) := by
  rw [runTx, persistent_view]
  simp [StorageFrame.finish, StorageFrame.getContractData, LedgerState.runTx, ExceptT.run,
    Storage.getContractData, Storage.valueAt, LedgerState.projectStorage, LedgerState.refOfSlot,
    Storage.enforce, Storage.Access.permits, Storage.Context.slot, Snapshot.context, prepared,
    record, dataKey, persistent, ctx, Bind.bind, Except.bind, Dispatch.Action.bind, Dispatch.Action.read]
  rfl

end RestoredFrameTests
#assert_module_standard_axioms
