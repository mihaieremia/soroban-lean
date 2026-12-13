import SorobanLean.Host.StorageFrame

namespace StorageFrameTests

open SorobanLean.Host SorobanLean.Host.StorageFrame

def ctx (access : Storage.Access) : LedgerState.Context :=
  { storage := ⟨1, fun _ => some .readWrite, 119, 199⟩
    ttlContext := ⟨(), fun _ => some access, 119, 199⟩
    source := 4 }

def initial : LedgerState.State :=
  { store := fun _ => none
    auth := SourceAccountAuth.State.start 4 ⟨1, "start", []⟩ []
    contractTtl := fun slot => match slot.key with
      | .instance 1 => some ⟨.instance (.wasm 22), some 900⟩
      | _ => none
    events := #[] }

def mixed : Action RuntimeVal := do
  putContractData .instance (.u32 1) (.u32 42)
  putContractData .persistent (.u32 2) (.u32 3)
  pure .void

theorem late_failure :
    runTx (ctx .readOnly) mixed initial =
      (.error (.hostError 3 5), LedgerState.rollbackChild initial initial) := rfl

def one : Storage.Slot Auth.ContractId RuntimeVal := ⟨1, .instance, .u32 1⟩
def two : Storage.Slot Auth.ContractId RuntimeVal := ⟨1, .persistent, .u32 2⟩
def first := Storage.updateSlot initial.store one (some ⟨.u32 42, none⟩)
def second := Storage.updateSlot first two (some ⟨.u32 3, some 199⟩)

theorem commit_both :
    let (result, s) := runTx (ctx .readWrite) mixed initial
    result = .ok .void ∧
    s.contractTtl (ContractTtl.slot (.instance 1)) = some ⟨.instance (.wasm 22), some 900⟩ ∧
    s.store ⟨1, .persistent, .u32 2⟩ = some ⟨.u32 3, some 199⟩ ∧
    s.store ⟨1, .instance, .u32 1⟩ = some ⟨.u32 42, none⟩ :=
  ⟨rfl, rfl, Storage.update_slot_same first two _, by
    change second one = _
    rw [second, Storage.update_slot_other _ _ _ _ (by simp [one, two]), first, Storage.update_slot_same]⟩

theorem local_visibility :
    ((getContractData .instance (.u32 1) (ctx .readWrite) true).run
      { initial with store := first }).fst = .ok (.u32 42, true) := by
  simp [getContractData, bind, Dispatch.Action.bind, Dispatch.Action.read,
    Storage.getContractData, Except.bind, Storage.valueAt,
    LedgerState.projectStorage, LedgerState.refOfSlot, Storage.Context.slot, first, one, ctx]
  rfl

theorem delete_visibility :
    ((hasContractData .instance (.u32 1) (ctx .readWrite) true).run
      { initial with store := Storage.updateSlot first one none }).fst = .ok (false, true) := by
  simp [hasContractData, Storage.hasContractData, Storage.valueAt,
    LedgerState.projectStorage, LedgerState.refOfSlot, Storage.Context.slot, one, ctx]
  rfl

theorem missing_delete_marks_dirty :
    runTx (ctx .readOnly) (do
      delContractData .instance (.u32 1)
      return .void) initial =
      (.error (.hostError 3 5), LedgerState.rollbackChild initial initial) := rfl

theorem read_only_clean :
    runTx (ctx .readOnly) (do
      let _ ← hasContractData .instance (.u32 1)
      return .void) initial = (.ok .void, initial) := rfl

theorem contract_error_precedes_flush :
    runTx (ctx .readOnly) (do
      let _ ← mixed
      return .error ⟨0, 17⟩) initial =
      (.error (.contractError 17), LedgerState.rollbackChild initial initial) := rfl

end StorageFrameTests
#assert_module_standard_axioms
