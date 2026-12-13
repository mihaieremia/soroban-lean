import SorobanLean.Host.Dispatch

namespace DispatchTests
open SorobanLean.Host SorobanLean.Host.LedgerState SorobanLean.Host.Dispatch

def parent : Target := ⟨1, "start", []⟩
def child : Target := ⟨2, "record", [.u32 42]⟩
def outer : Target := ⟨3, "forward", []⟩
def prior : Events.ContractEvent := ⟨1, [], .void, false, true⟩
def reported : Events.ContractEvent := ⟨2, [], .u32 42, false, true⟩

def ctx : Context :=
  { storage := ⟨1, fun _ => some .readWrite, 119, 199⟩
    ttlContext := ⟨(), fun _ => some .readOnly, 119, 199⟩
    time := ⟨100,1099⟩
    source := 4 }

def ledger : ContractTtl.State := fun slot =>
  match slot.key with
  | .instance id =>
    if id = 2 then some ⟨.instance (.wasm 22), some 900⟩
    else if id = 3 then some ⟨.instance .stellarAsset, some 900⟩
    else none
  | .code hash => if hash = 22 then some ⟨.wasmCode, some 900⟩ else none
  | _ => none

def initial : State :=
  { store := fun _ => none
    auth := SourceAccountAuth.State.start 4 parent []
    contractTtl := ledger
    events := #[prior] }

def registry : Registry := fun exec name =>
  if exec = .wasm 22 ∧ name = "record" then
    some fun c args => do
      let [v] := args | Action.fail (.contractError 1)
      Action.put c .persistent (.u32 7) v
      Action.publish c [] v
      pure v
  else none

def slot (id : Auth.ContractId) : Storage.Slot Auth.ContractId RuntimeVal :=
  ⟨id, .persistent, .u32 7⟩

theorem dispatch_by_hash :
    let (result, s) := (invoke registry ctx child).run initial
    result = .ok (.u32 42) ∧ s.activeFrames = [parent] ∧
    s.store (slot 2) = some ⟨.u32 42, some 199⟩ ∧ s.store (slot 1) = none ∧
    Events.Buffer.contractEvents s.events = [prior, reported] :=
  ⟨rfl, rfl, Storage.update_slot_same initial.store (slot 2) (some ⟨.u32 42, some 199⟩), by
    change Storage.updateSlot initial.store (slot 2) (some ⟨.u32 42, some 199⟩) (slot 1) = _
    simp [slot, Storage.updateSlot, initial], rfl⟩

/-- This synthetic built-in action is only a test of frame composition. -/
def nested (err : ScError) : Registry := fun exec name =>
  if exec = .stellarAsset ∧ name = "forward" then
    some fun c _ => do
      let v ← invoke registry c child
      Action.publish c [] v
      pure (.error err)
  else none

theorem parent_failure_after_child_success :
    let (result, s) := (tryInvoke (nested ⟨0, 17⟩) ctx outer).run initial
    result = .ok (.error ⟨0, 17⟩) ∧ s.store (slot 2) = none ∧
    s.activeFrames = [parent] ∧ Events.Buffer.contractEvents s.events = [prior] ∧
    s.events.toList = [prior, {reported with inSuccessfulCall := false},
      ⟨3, [], .u32 42, false, false⟩] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem noncontract_error_value :
    ((invoke (nested ⟨3, 5⟩) ctx outer).run initial).1 = .error (.hostError 2 6) := rfl

theorem unknown_export :
    (tryInvoke registry ctx {child with function := "other"}).run initial =
      (.error .unsupportedValue, initial) := rfl

theorem reserved :
    (invoke registry ctx {child with function := "__constructor"}).run initial =
      (.error (.hostError 2 6), initial) := rfl

theorem reentry_before_lookup :
    (invoke registry ctx parent).run initial = (.error (.hostError 2 6), initial) := rfl

theorem missing_instance :
    (invoke registry ctx {child with contract := 4}).run initial =
      (.error (.hostError 3 3), initial) := rfl

theorem code_footprint :
    let limited := {ctx with ttlContext.footprint := fun s =>
      if s.key = ContractTtl.Key.instance 2 then some .readOnly else none}
    (tryInvoke registry limited child).run initial = (.error (.hostError 3 5), initial) := rfl

end DispatchTests
#assert_module_standard_axioms
