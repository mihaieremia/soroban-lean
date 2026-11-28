import NativeDispatchX2.FixtureInvocation
import NativeDispatchX2.FixtureInvocationEntry
import NativeDispatchX2.StoreBorrow

namespace NativeDispatchX2.InvocationPhases

open Aeneas.Std
open SorobanLean Host Wasm
open NativeDispatchX2.FixtureInvocation (invokeFixture)
open NativeDispatchX2.Invocation (chargeBlock finishOutcome invokeFromBlock invokeFromCall pendingOutcome settleStore)
open NativeDispatchX2.FinalSettlement (CallResult ExportResult settlementStatus settlementWord)
open NativeDispatchX2.InvocationEntry (Gate)
open NativeDispatchX2.SharedHost (budgetCell meteringState writeBudget)
open NativeDispatchX2.WasmiAddress (CodeMap StoreArenas instantiate prepareRun)
open NativeDispatchX2.WasmiCall (WasmiInstance WasmiStore outcomeStore packStore trampoline unpackStore)
open NativeWasmiHostCall (Active Callback Instruction Lookup Word callStep)

def callPending (code : Array Instruction) (lookup : Lookup WasmiStore)
    (state : Active WasmiStore) (recursion maximum : Nat) : Result (CallResult × WasmiStore) :=
  match callStep code lookup state recursion maximum with
  | some out => Aeneas.Std.bind (pendingOutcome out) (fun pending => .ok (pending, unpackStore (outcomeStore out)))
  | none => .fail .undef

def finishCall (result : CallResult × WasmiStore) : Result (ExportResult × WasmiStore) :=
  settleStore result.2 result.1

theorem call_pending_factors (code : Array Instruction) (lookup : Lookup WasmiStore)
    (state : Active WasmiStore) (recursion maximum : Nat) :
    invokeFromCall code lookup state recursion maximum =
      Aeneas.Std.bind (callPending code lookup state recursion maximum) finishCall := by
  unfold invokeFromCall callPending
  cases callStep code lookup state recursion maximum with
  | none => simp only [bind_fail]
  | some out =>
    change finishOutcome out = Aeneas.Std.bind (Aeneas.Std.bind (pendingOutcome out) _) finishCall
    rw [finishOutcome, Aeneas.Std.bind_assoc]
    apply congrArg (Aeneas.Std.bind (pendingOutcome out))
    funext pending
    simp only [bind_ok, finishCall]

def blockPending (code : Array Instruction) (lookup : Lookup WasmiStore)
    (state : Active WasmiStore) (amount : BitVec 32) (recursion maximum : Nat) : Result (CallResult × WasmiStore) :=
  Aeneas.Std.bind (chargeBlock state.store amount) (fun charged =>
    match charged with
    | some store => callPending code lookup { state with store } recursion maximum
    | none => .ok (.Err (.Wasm .OutOfFuel), unpackStore state.store))

theorem block_pending_factors (code : Array Instruction) (lookup : Lookup WasmiStore)
    (state : Active WasmiStore) (amount : BitVec 32) (recursion maximum : Nat) :
    invokeFromBlock code lookup state amount recursion maximum =
      Aeneas.Std.bind (blockPending code lookup state amount recursion maximum) finishCall := by
  rw [invokeFromBlock, blockPending, Aeneas.Std.bind_assoc]
  apply congrArg (Aeneas.Std.bind (chargeBlock state.store amount))
  funext charged
  cases charged with
  | none => simp only [bind_ok, finishCall]
  | some store => exact call_pending_factors code lookup {state with store} recursion maximum

def fixturePending {Env : Type} (arena : StoreArenas WasmiStore) (code : CodeMap) (store : WasmiStore)
    (wire : Wire Env) (instances : Nat → WasmiInstance) (outside : Callback WasmiStore)
    (spare : List Word) (recursion maximum : Nat) : Result (CallResult × WasmiStore) :=
  let linked := instantiate arena code.headers.size (trampoline instances wire outside)
  let lowered := code.appendFixture
  match prepareRun linked lowered ⟨arena.owner, arena.instances.size⟩ with
  | none => .fail .undef
  | some root =>
    let call := { root with ip := root.ip + 1 }
    blockPending lowered.words linked.lookup ⟨call, [], ⟨[], spare⟩, packStore store⟩
      (fixtureBlockCharge.toBitVec.truncate 32) recursion maximum

theorem fixture_pending_factors {Env : Type} (arena : StoreArenas WasmiStore) (code : CodeMap) (store : WasmiStore)
    (wire : Wire Env) (instances : Nat → WasmiInstance) (outside : Callback WasmiStore)
    (spare : List Word) (recursion maximum : Nat) :
    invokeFixture arena code store wire instances outside spare recursion maximum =
      Aeneas.Std.bind (fixturePending arena code store wire instances outside spare recursion maximum) finishCall := by
  let linked := instantiate arena code.headers.size (trampoline instances wire outside)
  let lowered := code.appendFixture
  unfold invokeFixture fixturePending
  change (match prepareRun linked lowered ⟨arena.owner, arena.instances.size⟩ with
    | none => Result.fail .undef
    | some root => _) = Aeneas.Std.bind (match prepareRun linked lowered ⟨arena.owner, arena.instances.size⟩ with
    | none => Result.fail .undef
    | some root => _) finishCall
  cases prepareRun linked lowered ⟨arena.owner, arena.instances.size⟩ with
  | none => simp only [bind_fail]
  | some root => exact block_pending_factors _ _ _ _ recursion maximum

abbrev SettlementStatus := core.result.Result Unit U64

def settleFuelStore (store : WasmiStore) : Result (SettlementStatus × WasmiStore) :=
  let terminal := meteringState ⟨⟨store⟩, none⟩
  Aeneas.Std.bind
    (NativeFuelSettlement.Linked.settleWithRefCell store terminal.cell wrapFuelError)
    (fun (status, settled, next) => .ok (settlementStatus status, {settled with data := writeBudget store.data next}))

theorem settle_store_factors (store : WasmiStore) (pending : CallResult) :
    settleStore store pending =
      Aeneas.Std.bind (settleFuelStore store) (fun (status, next) =>
        Aeneas.Std.bind (NativeWasmiExport.Code.vm.proof_export_finish status pending)
          (fun reply => .ok (reply, next))) := by
  let terminal := meteringState ⟨⟨store⟩, none⟩
  let settled := NativeFuelSettlement.Linked.settleWithRefCell store terminal.cell wrapFuelError
  unfold settleStore settleFuelStore FinalSettlement.finish
  rw [Aeneas.Std.bind_assoc, Aeneas.Std.bind_assoc]
  change Aeneas.Std.bind settled _ = Aeneas.Std.bind settled _
  apply congrArg (Aeneas.Std.bind settled)
  funext result
  rcases result with ⟨status, final, budget⟩
  let reply := NativeWasmiExport.Code.vm.proof_export_finish (settlementStatus status) pending
  simp only [bind_ok]
  change Aeneas.Std.bind (Aeneas.Std.bind reply _) _ = Aeneas.Std.bind reply _
  rw [Aeneas.Std.bind_assoc]
  apply congrArg (Aeneas.Std.bind reply)
  funext word
  simp only [bind_ok]
  rfl

/-- Lift the audited cell access over a translated operation. The operation
is evaluated only after successful admission. A normal result writes into the
borrowed cell before releasing it. -/
def withStoreGuard {Store Reply : Type} (op : Store → Result (Reply × Store))
    (cell : StoreBorrow.Cell Store) : Result (Option Reply × StoreBorrow.Cell Store) :=
  if cell.borrowCount = 0 then
    Aeneas.Std.bind (op cell.store) (fun outcome => .ok (StoreBorrow.access (fun _ => outcome) cell))
  else .ok (none, cell)

theorem with_store_guard_idle {Store Reply : Type} (op : Store → Result (Reply × Store))
    (cell : StoreBorrow.Cell Store) (idle : cell.borrowCount = 0) :
    withStoreGuard op cell = Aeneas.Std.bind (op cell.store) (fun (reply, next) => .ok (some reply, ⟨0, next⟩)) := by
  rw [withStoreGuard, ite_eq_left idle]
  apply congrArg (Aeneas.Std.bind (op cell.store))
  funext outcome
  rcases outcome with ⟨reply, next⟩
  rw [StoreBorrow.access_releases _ _ idle]

theorem with_store_guard_busy {Store Reply : Type} (op : Store → Result (Reply × Store))
    (cell : StoreBorrow.Cell Store) (busy : cell.borrowCount ≠ 0) :
    withStoreGuard op cell = .ok (none, cell) := by
  rw [withStoreGuard, ite_eq_right busy]

private def contention : ExportResult :=
  .Err ⟨GuestError.word ⟨2, 7⟩⟩

def guardedFixtureTail {Env : Type} (arena : StoreArenas WasmiStore) (code : CodeMap)
    (cell : StoreBorrow.Cell WasmiStore) (wire : Wire Env) (instances : Nat → WasmiInstance)
    (outside : Callback WasmiStore) (spare : List Word) (recursion maximum : Nat) :
    Result (ExportResult × StoreBorrow.Cell WasmiStore) :=
  Aeneas.Std.bind
    (withStoreGuard (fun store => fixturePending arena code store wire instances outside spare recursion maximum) cell)
    (fun (called, afterCall) => match called with
      | none => .ok (contention, afterCall)
      | some pending =>
        Aeneas.Std.bind (withStoreGuard settleFuelStore afterCall) (fun (settled, final) =>
          match settled with
          | none => .ok (contention, final)
          | some status =>
            Aeneas.Std.bind (NativeWasmiExport.Code.vm.proof_export_finish status pending)
              (fun reply => .ok (reply, final))))

/-- After refill leaves the Store idle, both native mutable borrows succeed.
The call releases its guard even for a pending trap, and the settlement
releases its guard before Soroban resolves the pending result. -/
theorem guarded_fixture_tail_matches {Env : Type} (arena : StoreArenas WasmiStore) (code : CodeMap)
    (cell : StoreBorrow.Cell WasmiStore) (wire : Wire Env) (instances : Nat → WasmiInstance)
    (outside : Callback WasmiStore) (spare : List Word) (recursion maximum : Nat)
    (idle : cell.borrowCount = 0) :
    guardedFixtureTail arena code cell wire instances outside spare recursion maximum =
      Aeneas.Std.bind (invokeFixture arena code cell.store wire instances outside spare recursion maximum)
        (fun (reply, final) => .ok (reply, ⟨0, final⟩)) := by
  let execute := fun store => fixturePending arena code store wire instances outside spare recursion maximum
  rw [guardedFixtureTail, with_store_guard_idle execute cell idle, fixture_pending_factors,
    Aeneas.Std.bind_assoc, Aeneas.Std.bind_assoc]
  apply congrArg (Aeneas.Std.bind (execute cell.store))
  funext returned
  rcases returned with ⟨pending, terminal⟩
  simp only [bind_ok, finishCall]
  rw [with_store_guard_idle settleFuelStore ⟨0, terminal⟩ rfl, settle_store_factors,
    Aeneas.Std.bind_assoc, Aeneas.Std.bind_assoc]
  apply congrArg (Aeneas.Std.bind (settleFuelStore terminal))
  funext settled
  rcases settled with ⟨status, final⟩
  simp only [bind_ok, Aeneas.Std.bind_assoc]

def refillStore (store : WasmiStore) : Result (Gate × WasmiStore) :=
  Aeneas.Std.bind (Metering.refill (meteringState ⟨⟨store⟩, none⟩) wrapFuelError)
    (fun (status, next) =>
      .ok ((match status with | .Ok () => .ok () | .Err cause => .error (settlementWord cause).bv),
        next.caller.ctx.store))

/-- The first mutable borrow executes the same fuel refill as successful VM
entry after the invocation charge has been written into the live Host. -/
theorem guarded_refill_matches_entry (store : WasmiStore)
    (enabled : NativeWasmiFuel.Bridge.meteringEnabled store)
    (idle : (budgetCell store.data).borrowCount = 0)
    (clean : NativeWasmiFuel.Bridge.budgetCounters store.inner.fuel = {})
    (admitted : (InvocationEntry.charge (budgetCell store.data)).result = .Ok ()) :
    let charged := (InvocationEntry.charge (budgetCell store.data)).cell
    let start := {store with data := writeBudget store.data charged}
    ∃ filled,
      withStoreGuard refillStore ⟨0, start⟩ = .ok (some (.ok ()), ⟨0, filled⟩) ∧
      InvocationEntry.enterShared ⟨⟨store⟩, none⟩ (.ok ()) (.ok ()) =
        .ok (.ok (), ⟨⟨filled⟩, none⟩) := by
  let caller : SharedHost.Caller := ⟨⟨store⟩, none⟩
  let state := meteringState caller
  let charged := (InvocationEntry.charge (budgetCell store.data)).cell
  let start := {store with data := writeBudget store.data charged}
  let callerStart : SharedHost.Caller := ⟨⟨start⟩, none⟩
  let amount := NativeWasmiFuel.Bridge.fromWord (InvocationEntry.quotedFuel charged)
  let filled := (Metering.filledCaller callerStart amount).ctx.store
  have released : charged.borrowCount = 0 := (InvocationEntry.charge_matches _ idle).2.2.2
  have quoted : NativeBudget.Code.budget.Budget.get_wasmi_fuel_remaining charged = .ok (.Ok amount) := by
    rw [NativeBudget.Bridge.outer_fuel_result_projection, ite_eq_left released]
    exact NativeBudget.Bridge.get_wasmi_fuel_remaining_spec charged.contents
  refine ⟨filled, ?_, ?_⟩
  · change withStoreGuard refillStore ⟨0, start⟩ = _
    rw [with_store_guard_idle _ _ rfl]
    have refilled := Metering.refill_enabled_clean (meteringState callerStart) wrapFuelError enabled clean
    change Metering.refill (meteringState callerStart) wrapFuelError =
      Aeneas.Std.bind (NativeBudget.Code.budget.Budget.get_wasmi_fuel_remaining charged) _ at refilled
    unfold refillStore
    change Aeneas.Std.bind (Aeneas.Std.bind (Metering.refill (meteringState callerStart) wrapFuelError) _) _ = _
    rw [refilled, quoted, bind_ok, bind_ok]
    simp only [bind_ok]
    rfl
  · have entered := InvocationEntry.enter_clean state admitted enabled idle clean
    change Aeneas.Std.bind (InvocationEntry.enter state (.ok ()) (.ok ())) _ = _
    rw [entered, bind_ok]
    rfl

def guardedMeteredFixture {Env : Type} (arena : StoreArenas WasmiStore) (code : CodeMap)
    (cell : StoreBorrow.Cell WasmiStore) (wire : Wire Env) (instances : Nat → WasmiInstance)
    (outside : Callback WasmiStore) (spare : List Word) (recursion maximum : Nat) :
    Result (ExportResult × StoreBorrow.Cell WasmiStore) :=
  let receipt := InvocationEntry.charge (budgetCell cell.store.data)
  let charged := {cell with store := {cell.store with data := writeBudget cell.store.data receipt.cell}}
  match receipt.result with
  | .Err cause => .ok (.Err (settlementWord (Metering.wrapBudgetError cause)), charged)
  | .Ok () =>
    Aeneas.Std.bind (withStoreGuard refillStore charged) (fun (refilled, next) =>
      match refilled with
      | none => .ok (contention, next)
      | some (.error word) => .ok (.Err ⟨word⟩, next)
      | some (.ok ()) => guardedFixtureTail arena code next wire instances outside spare recursion maximum)

/-- With the export resolved and an idle Store, the guarded execution has
the same result and store as the checked metered fixture. Each of the three
mutable guards is released before the next operation starts. -/
theorem guarded_metered_fixture_matches {Env : Type} (arena : StoreArenas WasmiStore) (code : CodeMap)
    (store : WasmiStore) (wire : Wire Env) (instances : Nat → WasmiInstance)
    (outside : Callback WasmiStore) (spare : List Word) (recursion maximum : Nat)
    (enabled : NativeWasmiFuel.Bridge.meteringEnabled store)
    (idle : (budgetCell store.data).borrowCount = 0)
    (clean : NativeWasmiFuel.Bridge.budgetCounters store.inner.fuel = {}) :
    guardedMeteredFixture arena code ⟨0, store⟩ wire instances outside spare recursion maximum =
      Aeneas.Std.bind (FixtureInvocationEntry.invokeFromEntry arena code store (.ok ()) (.ok ()) wire
        instances outside spare recursion maximum) (fun (reply, final) => .ok (reply, ⟨0, final⟩)) := by
  let caller : SharedHost.Caller := ⟨⟨store⟩, none⟩
  let receipt := InvocationEntry.charge (budgetCell store.data)
  change _ = Aeneas.Std.bind (Aeneas.Std.bind (InvocationEntry.enterShared caller (.ok ()) (.ok ())) _) _
  cases status : receipt.result with
  | Err error =>
    have rejected := InvocationEntry.enter_charge_failure (meteringState caller) (.ok ()) (.ok ()) error status
    have entry :
        InvocationEntry.enterShared caller (.ok ()) (.ok ()) =
          .ok (.error (settlementWord (Metering.wrapBudgetError error)).bv,
            ⟨⟨{store with data := writeBudget store.data receipt.cell}⟩, none⟩) := by
      change Aeneas.Std.bind (InvocationEntry.enter (meteringState caller) (.ok ()) (.ok ())) _ = _
      rw [rejected, bind_ok]
      rfl
    rw [entry, bind_ok]
    simp only [guardedMeteredFixture, show (InvocationEntry.charge (budgetCell store.data)).result = .Err error from status,
      bind_ok]
    rfl
  | Ok accepted =>
    cases accepted
    obtain ⟨filled, refilled, entered⟩ := guarded_refill_matches_entry store enabled idle clean status
    rw [entered, bind_ok]
    simp only [guardedMeteredFixture, show (InvocationEntry.charge (budgetCell store.data)).result = .Ok () from status,
      refilled, bind_ok]
    exact guarded_fixture_tail_matches arena code ⟨0, filled⟩ wire instances outside spare recursion maximum rfl

end NativeDispatchX2.InvocationPhases

#audit_soroban_theorem NativeDispatchX2.InvocationPhases.call_pending_factors
#audit_soroban_theorem NativeDispatchX2.InvocationPhases.block_pending_factors
#audit_soroban_theorem NativeDispatchX2.InvocationPhases.fixture_pending_factors
#audit_soroban_theorem NativeDispatchX2.InvocationPhases.settle_store_factors
#audit_soroban_theorem NativeDispatchX2.InvocationPhases.with_store_guard_idle
#audit_soroban_theorem NativeDispatchX2.InvocationPhases.with_store_guard_busy
#audit_soroban_theorem NativeDispatchX2.InvocationPhases.guarded_fixture_tail_matches
#audit_soroban_theorem NativeDispatchX2.InvocationPhases.guarded_refill_matches_entry
#audit_soroban_theorem NativeDispatchX2.InvocationPhases.guarded_metered_fixture_matches
