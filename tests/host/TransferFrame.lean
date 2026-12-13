import SorobanLean.Host.TransferFrame

namespace TransferFrameTests

open SorobanLean.Host SorobanLean.Host.Dispatch SorobanLean.Host.LedgerState
open SorobanLean.Host.TransferFrame

def parent : Target := ⟨1, "start", []⟩
def sender : StrKey.Address := .contract 1
def recipient : StrKey.Address := .account 1
def third : StrKey.Address := .contract 9
def ctx : Context :=
  { storage := ⟨2, fun _ => some .readWrite, 119, 199⟩
    ttlContext := ⟨(), fun _ => some .readOnly, 119, 199⟩
    time := ⟨100, 1099⟩
    source := 4 }

def ledger : ContractTtl.State := fun item =>
  match item.key with
  | .instance id => some ⟨.instance (.wasm id), some 900⟩
  | .code _ => some ⟨.wasmCode, some 900⟩
  | _ => none

def initial : State :=
  { store := fun s =>
      match s.contract, s.durability, s.key with
      | 2, .persistent, .contractAddress 1 => some ⟨.u64 100, some 303⟩
      | 2, .persistent, .address 1 => some ⟨.u64 20, some 304⟩
      | 2, .persistent, .contractAddress 9 => some ⟨.u64 45, some 305⟩
      | _, _, _ => none
    auth := SourceAccountAuth.State.start 4 parent []
    contractTtl := ledger
    events := #[] }

def countKey : RuntimeVal := .symbol "count".toUTF8
def count := (ctx.forContract 3).storage.slot .persistent countKey

/-- Two variants of the first call to the counter hook. -/
def registry (allow : Bool) : Registry := counterRegistry 3 1 allow

def attempt (allow : Bool) :=
  TransferFrame.run ctx initial sender recipient 7 (registry allow) 3

def write (s : Store) (c : Context) (k v : RuntimeVal) : Store :=
  match Storage.putContractData c.storage s .persistent k v with
  | .ok t => t
  | .error _ => s

theorem commit_both_frames :
    let (result, s) := attempt true
    result = .ok .void ∧ s.activeFrames = [parent] ∧
      s.store (slot ctx sender) = some ⟨.u64 93, some 303⟩ ∧
      s.store (slot ctx recipient) = some ⟨.u64 27, some 304⟩ ∧
      s.store (slot ctx third) = some ⟨.u64 45, some 305⟩ ∧
      s.store count = some ⟨.u32 1, some 199⟩ :=
  by
    let st1 := write initial.store ctx (key sender) (.u64 93)
    let st2 := write st1 ctx (key recipient) (.u64 27)
    let st3 := write st2 (ctx.forContract 3) countKey (.u32 1)
    refine ⟨rfl, rfl, ?_⟩
    change st3 (slot ctx sender) = _ ∧ st3 (slot ctx recipient) = _ ∧
      st3 (slot ctx third) = _ ∧ st3 count = _
    simp [st3, st2, st1, write, Storage.put_contract_data_spec, Storage.enforce,
      Storage.Access.permits, Storage.updateSlot, slot, count, Storage.Context.slot, ctx,
      Context.forContract, key, sender, recipient, third]
    exact ⟨rfl, rfl, rfl, rfl⟩

theorem rollback_both_frames :
    let (result, s) := attempt false
    result = .error (.contractError 19) ∧ s.activeFrames = [parent] ∧
      s.store = initial.store ∧ s.contractTtl = initial.contractTtl ∧ s.store count = none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem denied_sender :
    let (result, s) := TransferFrame.run ctx initial third recipient 7 (registry true) 3
    result = .error Auth.invalidAction ∧ s.store = initial.store :=
  ⟨rfl, rfl⟩

theorem missing_recipient :
    let fresh := StrKey.Address.account 10
    let (result, s) := TransferFrame.run ctx initial sender fresh 100 (registry true) 3
    result = .ok .void ∧ s.store (slot ctx fresh) = some ⟨.u64 100, some 199⟩ :=
  by
    refine ⟨rfl, ?_⟩
    let fresh := StrKey.Address.account 10
    let st1 := write initial.store ctx (key sender) (.u64 0)
    let st2 := write st1 ctx (key fresh) (.u64 100)
    let st3 := write st2 (ctx.forContract 3) countKey (.u32 1)
    change st3 (slot ctx fresh) = _
    simp [st3, st2, st1, write, Storage.put_contract_data_spec, Storage.enforce,
      Storage.Access.permits, Storage.updateSlot, slot, Storage.Context.slot, ctx,
      Context.forContract, key, sender, fresh]
    all_goals rfl

end TransferFrameTests
#assert_module_standard_axioms
