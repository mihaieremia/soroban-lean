import SorobanLean.Host.MeteredTransaction

namespace MeteredTransactionTests

open SorobanLean.Host SorobanLean.Host.LedgerState SorobanLean.Host.MeteredTransaction

def ctx : Context :=
  { storage := ⟨1, fun _ => some .readWrite, 119, 199⟩, source := 4 }

def initial : State :=
  { store := fun _ => none
    auth := SourceAccountAuth.State.start 4 ⟨1, "start", []⟩ []
    contractTtl := fun _ => none
    events := #[] }

def budget (cpu memory : UInt64) : Budget.State :=
  ⟨{limit := cpu}, {limit := memory}⟩

def cost : Budget.Request := ⟨⟨5, 0⟩, ⟨8, 0⟩, false, 1, none⟩

def write (amount : BitVec 32) : Action Unit := do
  Action.charge cost
  Action.lift (.put ctx .persistent (.u32 1) (.u32 amount))
  Action.lift (.publish ctx [] (.u32 amount))
  Action.release 3
  Action.charge cost

def batch : List (BitVec 32 × Budget.State) :=
  [(1, budget 10 13), (2, budget 9 13), (3, budget 10 12)]

def written := (Dispatch.Action.put ctx .persistent (.u32 1) (.u32 1)).run initial

theorem first_write :
    Storage.valueAt written.2.store (ctx.storage.slot .persistent (.u32 1)) = some (.u32 1) :=
  (TransactionLaws.put_effect (ctx := ctx) (s := initial) (t := written.2)
    (d := .persistent) (key := .u32 1) (value := .u32 1) rfl).1

theorem late_errors :
    let (receipts, final) := history write initial batch
    receipts.map (·.outcome) = [.ok (), .error (.hostError 7 5), .error (.hostError 7 5)] ∧
    receipts.map (fun r => (r.budget.cpu.net, r.budget.memory.net, r.budget.memory.peak)) =
      [(10, 13, 13), (10, 5, 8), (10, 13, 13)] ∧
    Storage.valueAt final.store (ctx.storage.slot .persistent (.u32 1)) = some (.u32 1) ∧
    final.events.toList.map (·.inSuccessfulCall) = [true, false, false] ∧
    (Events.Buffer.contractEvents final.events).map (·.data) = [.u32 1] :=
  ⟨rfl, rfl, first_write, rfl, rfl⟩

def child : Action RuntimeVal := do
  write 4
  Action.lift (.fail (.contractError 17))

def parent : Action RuntimeVal := do
  Action.charge cost
  let value ← Action.tryEnter ⟨2, "record", []⟩ child
  Action.charge cost
  pure value

/-- A recoverable contract result leaves the child charges in place. -/
theorem recovered :
    let r := execute parent initial (budget 20 29)
    r.budget.cpu.net = 20 ∧ r.budget.memory.peak = 29 ∧
    r.trace.length = 5 ∧
    Storage.valueAt r.ledger.store (ctx.storage.slot .persistent (.u32 1)) = none ∧
    r.outcome = .ok (.error ⟨0, 17⟩) := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- If the child's second CPU charge fails, no parent continuation runs. -/
theorem exhausted :
    let r := execute parent initial (budget 14 29)
    r.budget.cpu.net = 15 ∧ r.budget.memory.net = 13 ∧ r.trace.length = 4 ∧
    r.outcome = .error (.hostError 7 5) ∧
    Storage.valueAt r.ledger.store (ctx.storage.slot .persistent (.u32 1)) = none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end MeteredTransactionTests
#assert_module_standard_axioms
