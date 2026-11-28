import NativeDispatchLedgerGetters.Getter

namespace NativeDispatchLedgerGetters

open Aeneas.Std
open SorobanLean Host Wasm
open NativeDispatchX2
open NativeDispatchX2.SharedHost (Caller StoreHost BudgetCell LedgerCell Reply budgetCell ledgerCell getterHost
  meteringState writeBudget observeShared)
open NativeWasmiFuel.Bridge (meteringEnabled withCallerStore)

/-- Execute the same native settlement, dispatch charge and refill receipts
    around either read-only getter's checked return or escalation. -/
def runReceipts {T Env : Type} (state : Metering.State T) (wire : Wire Env)
    (getter : Getter) (ledger : LedgerCell) : Result (Reply × Metering.State T) := do
  let entry ← Metering.enter state wrapFuelError
  match entry.result with
  | .error error => .ok (.error (entryTrap error), entry.next)
  | .ok () =>
    let pending ← prepareGetter wire getter ledger
    let (status, next) ← Metering.refill entry.next wrapFuelError
    .ok (match status with
      | .Ok () => (pending, next)
      | .Err error => (.error (fuelTrap error), next))

private theorem version_pending (ledger : LedgerCell) :
    NativeDispatchX2.pendingWord ledger =
      ((NativeDispatchX2.ledgerResult ledger).mapError GuestContext.errorTrap).map Value.fromU32 := by
  unfold NativeDispatchX2.pendingWord NativeDispatchX2.ledgerResult
  cases NativeDispatchX2.availableVersion ledger <;> rfl

private theorem run_with_witness {T Env : Type} (state : Metering.State T) (wire : Wire Env)
    (getter : Getter) (ledger : LedgerCell) :
    runReceipts state wire getter ledger =
      NativeDispatchX2.run state wrapFuelError wire (getterHost ledger) (meterWitness getter ledger) := by
  have same := (NativeDispatchX2.prepareResult_matches wire (getterHost ledger) (meterWitness getter ledger)).1
  rw [version_pending, witness_result] at same
  unfold runReceipts NativeDispatchX2.run
  rw [prepareGetter_matches, same]
  rfl

def modeled (getter : Getter) (ledger : LedgerCell) (costs : Budget.Schedule)
    (initial : NativeDispatchControl.Code.DispatchState) : Reply × NativeDispatchControl.Code.DispatchState :=
  (ImportDispatch.run (ImportDispatch.ledgerU32 costs (ledgerResult getter ledger)) #[]).run initial

theorem runReceipts_matches_modeled {T Env : Type} (state : Metering.State T) (wire : Wire Env)
    (getter : Getter) (ledger : LedgerCell) (guest : Option LedgerContext.Info)
    (enabled : meteringEnabled state.caller.ctx.store) (idle : state.cell.borrowCount = 0) :
    observeRun guest (runReceipts state wire getter ledger) =
      .ok (modeled getter ledger (NativeBudget.Bridge.schedule state.cell.contents) (projectState state guest)) := by
  rw [run_with_witness, NativeDispatchX2.run_matches_modeled state wrapFuelError wire (getterHost ledger)
    (meterWitness getter ledger) guest enabled idle, witness_result]
  rfl

private def nativeKind : Getter → NativeDispatchControl.Code.Getter
  | .sequence => .sequence
  | .maxLiveUntil => .maxLiveUntil

private def ledgerHooks (getter : Getter) (ledger : LedgerCell) : NativeDispatchControl.Code.host.Host where
  settle := fun state => (.ok (), state)
  charge := fun state => (.ok (), state)
  invoke := fun _ state =>
    match ledgerResult getter ledger with
    | .ok bits => (.ok ⟨Value.fromU32 bits⟩, state)
    | .error _ => (.error ⟨GuestError.word ⟨2, 7⟩⟩, state)
  augment := id
  validate := Except.ok
  marshal := fun word => .ok (.inr ⟨word.bv⟩)
  escalate := fun _ => .hostError 2 7
  refill := fun state => (.ok (), state)

def observeExtracted (getter : Getter) (ledger : LedgerCell) (costs : Budget.Schedule)
    (state : NativeDispatchControl.Code.DispatchState) : Result (Reply × NativeDispatchControl.Code.DispatchState) :=
  let host := NativeDispatchControl.withMetering costs (ledgerHooks getter ledger)
  match getter with
  | .sequence => NativeDispatchControl.observe
      (NativeDispatchControl.Code.vm.dispatch.ledger_proof.get_ledger_sequence (host, state))
  | .maxLiveUntil => NativeDispatchControl.observe
      (NativeDispatchControl.Code.vm.dispatch.ledger_proof.get_max_live_until_ledger (host, state))

private theorem hooks_agree (getter : Getter) (ledger : LedgerCell) (costs : Budget.Schedule)
    (state : NativeDispatchControl.Code.DispatchState) :
    (ImportDispatch.run (ImportDispatch.withBudget costs
      (NativeDispatchControl.hooks (ledgerHooks getter ledger) (nativeKind getter))) #[]).run state =
    modeled getter ledger costs state := by
  let hooks := NativeDispatchControl.hooks (ledgerHooks getter ledger) (nativeKind getter)
  unfold modeled
  rw [ImportDispatch.run_nullary_untraced (ImportDispatch.withBudget costs hooks) _ rfl rfl rfl (fun _ => rfl)]
  rw [ImportDispatch.run_nullary_untraced (ImportDispatch.ledgerU32 costs (ledgerResult getter ledger)) _
    rfl rfl rfl (fun _ => rfl)]
  cases result : ledgerResult getter ledger with
  | ok bits =>
    simp [hooks, ledgerHooks, result, NativeDispatchControl.hooks, ImportDispatch.withBudget,
      ImportDispatch.ledgerU32]
    rfl
  | error error =>
    cases error
    simp [hooks, ledgerHooks, result, NativeDispatchControl.hooks, ImportDispatch.withBudget,
      ImportDispatch.ledgerU32]
    rfl

theorem extracted_matches_modeled (getter : Getter) (ledger : LedgerCell) (costs : Budget.Schedule)
    (state : NativeDispatchControl.Code.DispatchState) :
    observeExtracted getter ledger costs state = .ok (modeled getter ledger costs state) := by
  have metered : observeExtracted getter ledger costs state =
      .ok ((ImportDispatch.run (ImportDispatch.withBudget costs
        (NativeDispatchControl.hooks (ledgerHooks getter ledger) (nativeKind getter))) #[]).run state) := by
    cases getter
    · exact NativeDispatchControl.sequence _ _
    · exact NativeDispatchControl.max_live_until _ _
  rw [metered, hooks_agree]

private def writeCells (host : StoreHost) (budget : BudgetCell) (ledger : LedgerCell) : StoreHost :=
  { host with payload := ⟨{ host.payload.budget with payload := budget }, ledger⟩ }

private def installHost (caller : Caller) (host : StoreHost) : Caller :=
  withCallerStore caller { caller.ctx.store with data := host }

private def finish (caller : Caller) (clone : StoreHost) (budget : BudgetCell) (ledger : LedgerCell) : Result Caller :=
  Result.ofOption ((NativeDispatchRc.dropNonfinal (writeCells clone budget ledger)).map (installHost caller)) .undef

/-- The native wrapper reads both fields through the Host cloned from Store.data.
    The budget receipt and restored ledger survive the final nonfinal drop. -/
def runShared {Env : Type} (caller : Caller) (wire : Wire Env) (getter : Getter) : Result (Reply × Caller) := do
  let (_, host) ← Result.ofOption (NativeDispatchRc.cloneCallerHost ⟨caller.ctx.store.data⟩) .undef
  let ledger := ledgerCell host
  let (reply, next) ← runReceipts ⟨caller, budgetCell host⟩ wire getter ledger
  let final ← finish next.caller host next.cell (readGetter getter ledger).after
  .ok (reply, final)

private theorem finish_clone (host : StoreHost) (caller : Caller) (budget : BudgetCell) (ledger : LedgerCell)
    (live : 0 < host.strong)
    (room : host.strong + NativeDispatchRc.Pinned.cloneStep < 2^NativeDispatchRc.Pinned.pointerWidth) :
    let clone := { host with strong := host.strong + NativeDispatchRc.Pinned.cloneStep }
    finish caller clone budget ledger = .ok (installHost caller (writeCells host budget ledger)) := by
  let clone := { host with strong := host.strong + NativeDispatchRc.Pinned.cloneStep }
  have dropped := NativeDispatchRc.dispatcher_drop_preserves_shared_writes ⟨host⟩ budget ledger live room
  rw [NativeDispatchRc.updateThroughDispatcher, NativeDispatchRc.clone_caller_same_locations ⟨host⟩ live room] at dropped
  change (NativeDispatchRc.dropNonfinal (writeCells clone budget ledger) >>= fun host' =>
    some (⟨host'⟩ : NativeDispatchRc.Caller BudgetCell LedgerCell)) =
    some ⟨writeCells host budget ledger⟩ at dropped
  change finish caller clone budget ledger = _
  cases status : NativeDispatchRc.dropNonfinal (writeCells clone budget ledger) with
  | none => simp [status] at dropped
  | some final =>
    have same : final = writeCells host budget ledger := by simpa [status] using dropped
    simp [finish, status, same]

private theorem shared_run {Env : Type} (caller : Caller) (wire : Wire Env) (getter : Getter)
    (live : 0 < caller.ctx.store.data.strong)
    (room : caller.ctx.store.data.strong + NativeDispatchRc.Pinned.cloneStep < 2^NativeDispatchRc.Pinned.pointerWidth) :
    runShared caller wire getter = (do
      let (reply, next) ← runReceipts (meteringState caller) wire getter (ledgerCell caller.ctx.store.data)
      .ok (reply, installHost next.caller (writeBudget caller.ctx.store.data next.cell))) := by
  let host := caller.ctx.store.data
  have same := NativeDispatchRc.clone_caller_same_locations ⟨host⟩ live room
  rw [runShared, same]
  simp only [Result.ofOption, bind_ok]
  apply congrArg (Aeneas.Std.bind _)
  funext result
  rcases result with ⟨reply, next⟩
  change Aeneas.Std.bind (finish next.caller { host with strong := host.strong + NativeDispatchRc.Pinned.cloneStep }
    next.cell (readGetter getter (ledgerCell host)).after) (fun final => .ok (reply, final)) = _
  rw [(getter_matches_shared_read getter (ledgerCell host)).2, finish_clone host next.caller next.cell
    (ledgerCell host) live room, bind_ok]
  rfl

theorem runShared_writeback {Env : Type} (caller : Caller) (wire : Wire Env) (getter : Getter)
    (live : 0 < caller.ctx.store.data.strong)
    (room : caller.ctx.store.data.strong + NativeDispatchRc.Pinned.cloneStep < 2^NativeDispatchRc.Pinned.pointerWidth)
    (reply : Reply) (next : Metering.State StoreHost)
    (ran : runReceipts (meteringState caller) wire getter (ledgerCell caller.ctx.store.data) = .ok (reply, next)) :
    ∃ final, runShared caller wire getter = .ok (reply, final) ∧
      final.ctx.store = { next.caller.ctx.store with data := writeBudget caller.ctx.store.data next.cell } ∧
      final.«instance» = next.caller.«instance» ∧
      NativeDispatchRc.hostLocations final.ctx.store.data = NativeDispatchRc.hostLocations caller.ctx.store.data ∧
      final.ctx.store.data.strong = caller.ctx.store.data.strong ∧
      final.ctx.store.data.payload.budget.strong = caller.ctx.store.data.payload.budget.strong ∧
      budgetCell final.ctx.store.data = next.cell ∧ ledgerCell final.ctx.store.data = ledgerCell caller.ctx.store.data := by
  rw [shared_run caller wire getter live room, ran, bind_ok]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem observeShared_matches {Env : Type} (caller : Caller) (wire : Wire Env) (getter : Getter)
    (guest : Option LedgerContext.Info) (live : 0 < caller.ctx.store.data.strong)
    (room : caller.ctx.store.data.strong + NativeDispatchRc.Pinned.cloneStep < 2^NativeDispatchRc.Pinned.pointerWidth) :
    observeShared guest (runShared caller wire getter) =
      observeRun guest (runReceipts (meteringState caller) wire getter (ledgerCell caller.ctx.store.data)) := by
  rw [shared_run caller wire getter live room]
  simp only [observeShared, observeRun, Aeneas.Std.bind_assoc]
  apply congrArg (Aeneas.Std.bind _)
  funext result
  rcases result with ⟨reply, next⟩
  change Aeneas.Std.bind (Result.ok (reply, installHost next.caller
    (writeBudget caller.ctx.store.data next.cell))) _ = _
  rw [bind_ok]
  rfl

theorem extracted_matches_shared_host {Env : Type} (caller : Caller) (wire : Wire Env) (getter : Getter)
    (guest : Option LedgerContext.Info) (enabled : meteringEnabled caller.ctx.store)
    (idle : (budgetCell caller.ctx.store.data).borrowCount = 0) (live : 0 < caller.ctx.store.data.strong)
    (room : caller.ctx.store.data.strong + NativeDispatchRc.Pinned.cloneStep < 2^NativeDispatchRc.Pinned.pointerWidth) :
    let state := meteringState caller
    let ledger := ledgerCell caller.ctx.store.data
    observeExtracted getter ledger (NativeBudget.Bridge.schedule state.cell.contents) (projectState state guest) =
      observeShared guest (runShared caller wire getter) := by
  dsimp only
  rw [extracted_matches_modeled, observeShared_matches caller wire getter guest live room,
    runReceipts_matches_modeled _ _ _ _ _ enabled idle]

end NativeDispatchLedgerGetters

#audit_soroban_theorem NativeDispatchLedgerGetters.runReceipts_matches_modeled
#audit_soroban_theorem NativeDispatchLedgerGetters.extracted_matches_modeled
#audit_soroban_theorem NativeDispatchLedgerGetters.runShared_writeback
#audit_soroban_theorem NativeDispatchLedgerGetters.extracted_matches_shared_host
