import NativeDispatchRc.Pinned
import SorobanLean.ProofAudit

namespace NativeDispatchRc

/-- The observable part of a live RcInner. Identities represent allocations. -/
structure RcView (α : Type) where
  identity : Nat
  strong : Nat
  payload : α

def cloneRc (cell : RcView α) : Option (Nat × RcView α) :=
  if 0 < cell.strong ∧ cell.strong + Pinned.cloneStep < 2^Pinned.pointerWidth then
    some (cell.identity, { cell with strong := cell.strong + Pinned.cloneStep })
  else none

/-- The drop branch that skips destruction and deallocation. -/
def dropNonfinal (cell : RcView α) : Option (RcView α) :=
  if Pinned.dropStep < cell.strong then
    some { cell with strong := cell.strong - Pinned.dropStep }
  else none

structure HostFields (Budget Ledger : Type) where
  budget : RcView Budget
  ledger : Ledger

abbrev Host (Budget Ledger : Type) := RcView (HostFields Budget Ledger)

/-- The Host handle referenced by Caller::data through Store::data. -/
structure Caller (Budget Ledger : Type) where
  storeData : Host Budget Ledger

/-- The ledger cell is embedded in HostImpl, so its location is a field of
    the Host allocation. The budget field instead holds its own Rc. -/
structure LedgerLocation where
  hostAllocation : Nat

structure Locations where
  host : Nat
  ledger : LedgerLocation
  budget : Nat

def hostLocations (host : Host Budget Ledger) : Locations :=
  ⟨host.identity, ⟨host.identity⟩, host.payload.budget.identity⟩

def cloneCallerHost (caller : Caller Budget Ledger) : Option (Locations × Host Budget Ledger) :=
  (cloneRc caller.storeData).map fun pair => (hostLocations pair.2, pair.2)

theorem clone_caller_same_locations (caller : Caller Budget Ledger)
    (live : 0 < caller.storeData.strong)
    (room : caller.storeData.strong + Pinned.cloneStep < 2^Pinned.pointerWidth) :
    cloneCallerHost caller =
      some (hostLocations caller.storeData,
        { caller.storeData with strong := caller.storeData.strong + Pinned.cloneStep }) := by
  simp [cloneCallerHost, cloneRc, live, room, hostLocations]

theorem budget_cloned_same_allocation (host : Host Budget Ledger)
    (live : 0 < host.payload.budget.strong)
    (room : host.payload.budget.strong + Pinned.cloneStep < 2^Pinned.pointerWidth) :
    cloneRc host.payload.budget =
      some ((hostLocations host).budget,
        { host.payload.budget with strong := host.payload.budget.strong + Pinned.cloneStep }) := by
  simp [cloneRc, live, room, hostLocations]

theorem clone_drop_restores_referent (original : RcView α)
    (live : 0 < original.strong)
    (room : original.strong + Pinned.cloneStep < 2^Pinned.pointerWidth) :
    (cloneRc original >>= fun (_, next) => dropNonfinal next) = some original := by
  have nonfinal : Pinned.dropStep < original.strong + Pinned.cloneStep := by
    simpa [Pinned.cloneStep, Pinned.dropStep] using Nat.succ_lt_succ live
  have count : original.strong + Pinned.cloneStep - Pinned.dropStep = original.strong := by
    simp [Pinned.cloneStep, Pinned.dropStep]
  simp [cloneRc, live, room, dropNonfinal, nonfinal, count]

/-- Dispatch borrows the budget handle through `AsBudget`, incrementing only
    the outer Host reference count. Each field effect targets the same cell. -/
def updateThroughDispatcher (caller : Caller Budget Ledger) (budget : Budget) (ledger : Ledger) :
    Option (Caller Budget Ledger) := do
  let (_, host) ← cloneCallerHost caller
  let budgetCell := { host.payload.budget with payload := budget }
  let host ← dropNonfinal { host with payload := ⟨budgetCell, ledger⟩ }
  pure ⟨host⟩

theorem dispatcher_drop_preserves_shared_writes (caller : Caller Budget Ledger)
    (budget : Budget) (ledger : Ledger) (live : 0 < caller.storeData.strong)
    (room : caller.storeData.strong + Pinned.cloneStep < 2^Pinned.pointerWidth) :
    updateThroughDispatcher caller budget ledger =
      some ⟨{ caller.storeData with
        payload := ⟨{ caller.storeData.payload.budget with payload := budget }, ledger⟩ }⟩ := by
  simp [updateThroughDispatcher, clone_caller_same_locations caller live room,
    dropNonfinal, live, Pinned.cloneStep, Pinned.dropStep]

/-- The two temporary handles share the original allocations. Writes through
    those handles replace the observed payloads of those same referents. -/
def updateThroughClones (caller : Caller Budget Ledger) (budget : Budget) (ledger : Ledger) :
    Option (Caller Budget Ledger) := do
  let (_, host) ← cloneCallerHost caller
  let (_, budgetCell) ← cloneRc host.payload.budget
  let budgetCell ← dropNonfinal { budgetCell with payload := budget }
  let host ← dropNonfinal { host with payload := ⟨budgetCell, ledger⟩ }
  pure ⟨host⟩

theorem clone_drop_preserves_shared_writes (caller : Caller Budget Ledger)
    (budget : Budget) (ledger : Ledger)
    (hostLive : 0 < caller.storeData.strong) (budgetLive : 0 < caller.storeData.payload.budget.strong)
    (hostRoom : caller.storeData.strong + Pinned.cloneStep < 2^Pinned.pointerWidth)
    (budgetRoom : caller.storeData.payload.budget.strong + Pinned.cloneStep < 2^Pinned.pointerWidth) :
    updateThroughClones caller budget ledger =
      some ⟨{ caller.storeData with
        payload := ⟨{ caller.storeData.payload.budget with payload := budget }, ledger⟩ }⟩ := by
  simp [updateThroughClones, clone_caller_same_locations caller hostLive hostRoom,
    budget_cloned_same_allocation caller.storeData budgetLive budgetRoom, dropNonfinal,
    hostLive, budgetLive, Pinned.cloneStep, Pinned.dropStep]

end NativeDispatchRc

#audit_soroban_theorem NativeDispatchRc.clone_caller_same_locations
#audit_soroban_theorem NativeDispatchRc.budget_cloned_same_allocation
#audit_soroban_theorem NativeDispatchRc.clone_drop_restores_referent
#audit_soroban_theorem NativeDispatchRc.dispatcher_drop_preserves_shared_writes
#audit_soroban_theorem NativeDispatchRc.clone_drop_preserves_shared_writes
