import SorobanLean.Host.FrameTtl
import SorobanLean.SDK.LedgerBindings

namespace FrameTtlTests

open SorobanLean.Host SorobanLean.Host.StorageFrame SorobanLean.Host.FrameTtl

def ctx : LedgerState.Context :=
  { storage := ⟨1, fun _ => some .readWrite, 105, 110⟩
    ttlContext := ⟨(), fun _ => some .readOnly, 105, 110⟩
    time := ⟨100, 200⟩
    source := 4 }

def initial : LedgerState.State :=
  { store := fun s => match s.contract, s.durability, s.key with
      | 1, .persistent, .u32 2 => some ⟨.u32 3, some 110⟩
      | 1, .temporary, .u32 1 => some ⟨.u32 42, some 105⟩
      | _, _, _ => none
    auth := SourceAccountAuth.State.start 4 ⟨1, "start", []⟩ []
    contractTtl := fun slot => match slot.key with
      | .instance 1 => some ⟨.instance (.wasm 22), some 110⟩
      | .code 22 => some ⟨.wasmCode, some 120⟩
      | .instance 2 => some ⟨.instance (.wasm 44), some 110⟩
      | _ => none
    events := #[] }

def limited : Request := .contract 1 .both (.limited 80 10 25)
def raiseData : Request := .data .persistent (.u32 2) (.threshold 10 150)

theorem committed_data_cap :
    let (result, s) := runTx ctx (extend raiseData *> pure .void) initial
    result = .ok .void ∧ s.store ⟨1, .persistent, .u32 2⟩ = some ⟨.u32 3, some 200⟩ :=
  ⟨rfl, Storage.update_slot_same _ _ _⟩

theorem temporary_over_ceiling :
    runTx ctx (extend (.data .temporary (.u32 1) (.threshold 5 150)) *> pure .void) initial =
      (.error (.hostError 3 6), LedgerState.rollbackChild initial initial) := rfl

theorem data_v2_below_minimum :
    (runTx ctx (extend (.data .temporary (.u32 1) (.limited 7 3 12)) *> pure .void)
      initial).2.store ⟨1, .temporary, .u32 1⟩ = some ⟨.u32 42, some 105⟩ := rfl

theorem v2_both :
    let (result, s) := runTx ctx (extend limited *> pure .void) initial
    result = .ok .void ∧
    s.contractTtl (ContractTtl.slot (.instance 1)) = some ⟨.instance (.wasm 22), some 135⟩ ∧
    s.contractTtl (ContractTtl.slot (.code 22)) = some ⟨.wasmCode, some 145⟩ :=
  ⟨rfl, rfl, rfl⟩

theorem threshold_partial_failure :
    runTx ctx (extend (.contract 2 .both (.threshold 11 80)) *> pure .void) initial =
      (.error (.hostError 3 3), LedgerState.rollbackChild initial initial) := rfl

theorem mixed_flush_failure :
    runTx ctx (do
      putContractData .instance (.u32 20) (.u32 21)
      extend raiseData
      extend limited
      return .void) initial =
        (.error (.hostError 3 5), LedgerState.rollbackChild initial initial) := rfl

theorem later_contract_error :
    runTx ctx (extend limited *> pure (.error ⟨0, 17⟩)) initial =
      (.error (.contractError 17), LedgerState.rollbackChild initial initial) := rfl

def tag : ByteArray := ⟨#[1]⟩
def ref : ContractTtl.RefKey := ⟨.contractAddress 1, tag⟩
def wasmHash : ByteArray := Int256Codec.u256_val_to_be_bytes 22

def referenced : LedgerState.State :=
  { initial with contractTtl := fun slot => match slot.key with
      | .reference _ => some ⟨.reference wasmHash, some 110⟩
      | _ => initial.contractTtl slot }

theorem tag_deadline_visible_in_both_views :
    let (result, s) := runTx ctx
      (extend (.data .persistent (.executableTag tag) (.limited 80 10 25)) *> pure .void) referenced
    result = .ok .void ∧
    s.contractTtl (ContractTtl.slot (.reference ref)) = some ⟨.reference wasmHash, some 135⟩ ∧
    s.store ⟨1, .persistent, .executableTag tag⟩ = some ⟨.bytes wasmHash, some 135⟩ := by
  refine ⟨rfl, ?_, Storage.update_slot_same _ _ _⟩
  let slot : Storage.Slot Auth.ContractId RuntimeVal := ⟨1, .persistent, .executableTag tag⟩
  let store := LedgerState.projectStorage referenced.contractTtl referenced.store
  change LedgerState.projectReferences (Storage.updateSlot store slot (some ⟨.bytes wasmHash, some 135⟩))
    referenced.contractTtl (ContractTtl.slot (.reference ref)) = _
  simp [LedgerState.projectReferences, ContractTtl.slot, LedgerState.slotOfRef, ref, slot]
  rfl

theorem legacy_instance (c : LedgerState.Context) (s : LedgerState.State)
    (id : Auth.ContractId) (th target : UInt32) :
    step c s (.contract id .instance (.threshold th target)) =
      SorobanLean.SDK.LedgerBindings.extendInstance c s (.contract id) th target := rfl

theorem legacy_code (c : LedgerState.Context) (s : LedgerState.State)
    (id : Auth.ContractId) (th target : UInt32) :
    step c s (.contract id .code (.threshold th target)) =
      SorobanLean.SDK.LedgerBindings.extendCode c s (.contract id) th target := rfl

end FrameTtlTests
#assert_module_standard_axioms
