import SorobanLean.SDK.InstanceTtl

namespace InstanceTtlTests
open SorobanLean.Host SorobanLean.SDK.StorageCodecs SorobanLean.SDK.InstanceTtl

def context (access : Storage.Access) : LedgerState.Context :=
  { storage := ⟨1, fun _ => none, 105, 110⟩
    ttlContext := ⟨(), fun _ => some access, 105, 110⟩
    time := ⟨100, 200⟩
    source := 4 }

def initial : LedgerState.State :=
  { store := fun _ => none
    auth := SourceAccountAuth.State.start 4 ⟨1, "start", []⟩ []
    contractTtl := fun slot => match slot.key with
      | .instance 1 => some ⟨.instance (.wasm 22), some 110⟩
      | .code 22 => some ⟨.wasmCode, some 120⟩
      | _ => none
    events := #[] }

def insert := editAndExtend KeyCodec.u32 ValCodec.u32 7 (some 55)
def erase := editAndExtend KeyCodec.u32 ValCodec.u32 7 none

theorem commit_limited :
    let (result, s) := StorageFrame.runTx (context .readWrite) (insert (.limited 80 10 25)) initial
    result = .ok .void ∧
    s.contractTtl (ContractTtl.slot (.instance 1)) = some ⟨.instance (.wasm 22), some 135⟩ ∧
    s.contractTtl (ContractTtl.slot (.code 22)) = some ⟨.wasmCode, some 145⟩ ∧
    s.store ⟨1, .instance, .u32 7⟩ = some ⟨.u32 55, none⟩ :=
  ⟨rfl, rfl, rfl, Storage.update_slot_same _ _ _⟩

theorem erase_after_commit :
    let ctx := context .readWrite
    let (_, afterInsert) := StorageFrame.runTx ctx (insert (.limited 80 10 25)) initial
    let (result, s) := StorageFrame.runTx ctx (erase (.threshold 35 150)) afterInsert
    result = .ok .void ∧
    s.contractTtl (ContractTtl.slot (.instance 1)) = some ⟨.instance (.wasm 22), some 200⟩ ∧
    s.contractTtl (ContractTtl.slot (.code 22)) = some ⟨.wasmCode, some 145⟩ ∧
    s.store ⟨1, .instance, .u32 7⟩ = none :=
  ⟨rfl, rfl, rfl, Storage.update_slot_same _ _ _⟩

theorem read_only_rolls_back :
    StorageFrame.runTx (context .readOnly) (insert (.limited 80 10 25)) initial =
      (.error (.hostError 3 5), LedgerState.rollbackChild initial initial) := rfl

theorem inconsistent_limits_roll_back :
    StorageFrame.runTx (context .readWrite) (insert (.limited 80 30 25)) initial =
      (.error (HostError.ofStorageError .invalidInput), LedgerState.rollbackChild initial initial) := rfl

theorem below_minimum :
    deadline ⟨100, 200⟩ 110 (.limited 19 10 25) = 110 := rfl

theorem at_minimum :
    deadline ⟨100, 200⟩ 110 (.limited 20 10 25) = 120 := rfl

end InstanceTtlTests
#assert_module_standard_axioms
