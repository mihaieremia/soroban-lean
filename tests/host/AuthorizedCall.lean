import SorobanLean.Host.AuthorizedCall

namespace AuthorizedCallTests
open SorobanLean.Host SorobanLean.Host.LedgerState SorobanLean.Host.Dispatch
open SorobanLean.Host.AuthorizedCall

def parent : Target := ⟨1, "start", []⟩
def relay : Target := ⟨2, "relay", []⟩
def leaf : Target := ⟨3, "record", [.u32 42, .u32 7]⟩
def permit : Auth.Tree RuntimeVal := .node {leaf with args := []} []

def ctx : Context :=
  { storage := ⟨1, fun _ => some .readWrite, 119, 199⟩
    ttlContext := ⟨(), fun _ => some .readOnly, 119, 199⟩
    time := ⟨100,1099⟩
    source := 4 }

def ledger : ContractTtl.State := fun slot =>
  match slot.key with
  | .instance id => some ⟨.instance (.wasm id), some 900⟩
  | .code _ => some ⟨.wasmCode, some 900⟩
  | _ => none

def initial : State :=
  { store := fun _ => none
    auth := SourceAccountAuth.State.start 4 parent []
    contractTtl := ledger
    events := #[] }

def record : Registry := fun exec name =>
  if exec = .wasm 3 ∧ name = "record" then
    some fun c args => do
      let [v, k] := args | Action.fail (.contractError 1)
      requireAuth c (.contract 1) (.explicit [])
      Action.put c .persistent k v
      Action.publish c [] v
      pure v
  else none

def route (abort : Bool) : Registry := fun exec name =>
  if exec = .wasm 2 ∧ name = "relay" then
    some fun c _ => do
      requireAuth c (.contract 1)
      let v ← invoke record c leaf
      if abort then Action.fail (.contractError 19) else pure v
  else none

def run (abort : Bool) (grants : List (Auth.Tree RuntimeVal)) : Action RuntimeVal := do
  grant grants
  invoke (route abort) ctx relay

def slot : Storage.Slot Auth.ContractId RuntimeVal := ⟨3, .persistent, .u32 7⟩

theorem nested_commit :
    let (result, s) := (run false [permit]).run initial
    result = .ok (.u32 42) ∧ s.activeFrames = [parent] ∧ s.auth.invokerTrackers = [] ∧
    s.store slot = some ⟨.u32 42, some 199⟩ ∧
    Events.Buffer.contractEvents s.events = [⟨3, [], .u32 42, false, true⟩] :=
  ⟨rfl, rfl, rfl, Storage.update_slot_same initial.store slot (some ⟨.u32 42, some 199⟩), rfl⟩

theorem different_args :
    let (result, s) := (run false [.node leaf []]).run initial
    result = .error Auth.invalidAction ∧ s.store slot = none ∧
    s.auth.invokerTrackers = [] ∧ s.activeFrames = [parent] :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem outer_rollback :
    let (result, s) := (run true [permit]).run initial
    result = .error (.contractError 19) ∧ s.store slot = none ∧
    Events.Buffer.contractEvents s.events = [] ∧ s.auth.invokerTrackers = [] ∧
    s.activeFrames = [parent] := ⟨rfl, rfl, rfl, rfl, rfl⟩

def signedCtx : Context :=
  {ctx with signedAuthorization :=
              some ⟨Vector.replicate 32 0, ctx.time, ⟨(), fun _ => some .readWrite, 119, 199⟩⟩}

def signed : State :=
  {initial with signedAuthorization := some
                  { source := 4, frames := [parent], trackers := [], nonces := fun _ => none, effects := () }}

theorem signed_manager_invoker :
    let forward : Action RuntimeVal := do
      grant [permit]
      invoke (route false) signedCtx relay
    let (result, s) := forward.run signed
    result = .ok (.u32 42) ∧ s.activeFrames = [parent] ∧
      s.signedAuthorization.map (·.invokerTrackers) = some [] := ⟨rfl, rfl, rfl⟩

end AuthorizedCallTests
#assert_module_standard_axioms
