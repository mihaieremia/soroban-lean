import NativeDispatchX2.ArtifactCall
import NativeDispatchRc

namespace NativeDispatchX2.SharedHost

open Aeneas.Std
open SorobanLean Host Wasm
open NativeWasmiFuel.Bridge (meteringEnabled withCallerStore)

abbrev BudgetCell := NativeBudget.RefCellEffects.Cell
abbrev LedgerCell := NativeLedgerContext.SharedBorrow.Cell
abbrev StoreHost := NativeDispatchRc.Host BudgetCell LedgerCell
abbrev Caller := NativeWasmiFuel.Code.func.caller.Caller StoreHost
abbrev Reply := Except Trap (BitVec 64)

def budgetCell (host : StoreHost) : BudgetCell := host.payload.budget.payload

def ledgerCell (host : StoreHost) : LedgerCell := host.payload.ledger

def meteringState (caller : Caller) : Metering.State StoreHost :=
  ⟨caller, budgetCell caller.ctx.store.data⟩

/-- The x/2 getter reads a U32 ledger version. Its proof is independent of the allocation callbacks. -/
def getterHost (ledger : LedgerCell) : NativeLedgerContext.Code.host.Host :=
  { ledger := ledger.ledger
    borrowBlocked := decide (¬ NativeLedgerContext.SharedBorrow.canBorrow ledger.counter)
    allocateU64Index := fun _ => .error 0#u64
    chargeBytesCopy := fun _ => .error 0#u64
    allocateBytesIndex := fun _ => .error 0#u64 }

private def replaceStoreHost (caller : Caller) (host : StoreHost) : Caller :=
  withCallerStore caller { caller.ctx.store with data := host }

private def writeCells (host : StoreHost) (budget : BudgetCell) (ledger : LedgerCell) : StoreHost :=
  { host with payload := ⟨{ host.payload.budget with payload := budget }, ledger⟩ }

def writeBudget (host : StoreHost) (budget : BudgetCell) : StoreHost :=
  writeCells host budget (ledgerCell host)

private def finish (caller : Caller) (clone : StoreHost) (budget : BudgetCell) (ledger : LedgerCell) :
    Result Caller :=
  match NativeDispatchRc.dropNonfinal (writeCells clone budget ledger) with
  | some host => .ok (replaceStoreHost caller host)
  | none => .fail .undef

/-- Read both cells through the temporary Host cloned from the Wasmi store.
    The final drop publishes the budget receipt through that same allocation. -/
def runShared {Env : Type} (caller : Caller) (wire : Wire Env) : Result (Reply × Caller) := do
  match NativeDispatchRc.cloneCallerHost ⟨caller.ctx.store.data⟩ with
  | none => .fail .undef
  | some (_, host) =>
    let ledger := ledgerCell host
    let (reply, next) ← run ⟨caller, budgetCell host⟩ wrapFuelError wire (getterHost ledger) ledger
    let restored := (NativeLedgerContext.SharedBorrow.readVersion ledger).after
    let caller' ← finish next.caller host next.cell restored
    .ok (reply, caller')

private theorem finish_after_clone (host : StoreHost) (caller : Caller) (budget : BudgetCell)
    (ledger : LedgerCell) (live : 0 < host.strong)
    (room : host.strong + NativeDispatchRc.Pinned.cloneStep < 2^NativeDispatchRc.Pinned.pointerWidth) :
    let clone := { host with strong := host.strong + NativeDispatchRc.Pinned.cloneStep }
    finish caller clone budget ledger = .ok (replaceStoreHost caller (writeCells host budget ledger)) := by
  dsimp only
  let clone := { host with strong := host.strong + NativeDispatchRc.Pinned.cloneStep }
  have dropped := NativeDispatchRc.dispatcher_drop_preserves_shared_writes ⟨host⟩ budget ledger live room
  rw [NativeDispatchRc.updateThroughDispatcher, NativeDispatchRc.clone_caller_same_locations ⟨host⟩ live room] at dropped
  change (NativeDispatchRc.dropNonfinal (writeCells clone budget ledger) >>= fun host' =>
    some (⟨host'⟩ : NativeDispatchRc.Caller BudgetCell LedgerCell)) =
    some ⟨writeCells host budget ledger⟩ at dropped
  change finish caller clone budget ledger = _
  cases status : NativeDispatchRc.dropNonfinal (writeCells clone budget ledger) with
  | none => simp [status] at dropped
  | some next =>
    have same : next = writeCells host budget ledger := by simpa [status] using dropped
    rw [finish, status, same]

private theorem runShared_definition {Env : Type} (caller : Caller) (wire : Wire Env)
    (live : 0 < caller.ctx.store.data.strong)
    (room : caller.ctx.store.data.strong + NativeDispatchRc.Pinned.cloneStep < 2^NativeDispatchRc.Pinned.pointerWidth) :
    let ledger := ledgerCell caller.ctx.store.data
    runShared caller wire = (do
      let (reply, next) ← run (meteringState caller) wrapFuelError wire (getterHost ledger) ledger
      .ok (reply, replaceStoreHost next.caller (writeBudget caller.ctx.store.data next.cell))) := by
  let host := caller.ctx.store.data
  have same := NativeDispatchRc.clone_caller_same_locations ⟨host⟩ live room
  dsimp only
  rw [runShared, same]
  apply congrArg (Aeneas.Std.bind _)
  funext result
  rcases result with ⟨reply, next⟩
  change Aeneas.Std.bind (finish next.caller { host with strong := host.strong + NativeDispatchRc.Pinned.cloneStep }
    next.cell (NativeLedgerContext.SharedBorrow.readVersion (ledgerCell host)).after)
    (fun final => .ok (reply, final)) = _
  rw [show (NativeLedgerContext.SharedBorrow.readVersion (ledgerCell host)).after = ledgerCell host from
    NativeLedgerContext.SharedBorrow.readWith_preserves_cell (ledgerCell host) _,
    finish_after_clone host next.caller next.cell (ledgerCell host) live room, bind_ok]
  rfl

private theorem entry_keeps_store_data {T : Type} (state : Metering.State T)
    (entry : Metering.EntryReceipt T) (entered : Metering.enter state wrapFuelError = .ok entry) :
    entry.next.caller.ctx.store.data = state.caller.ctx.store.data := by
  by_cases enabled : meteringEnabled state.caller.ctx.store
  · cases settled : (Metering.settlementReceipt state).result with
    | Err error =>
      rw [Metering.enter_settlement_error state wrapFuelError enabled error settled] at entered
      cases Result.ok_injective entered
      rfl
    | Ok result =>
      cases result
      rw [Metering.enter_dispatch state wrapFuelError enabled settled] at entered
      cases Result.ok_injective entered
      rfl
  · rw [Metering.enter_disabled state wrapFuelError enabled] at entered
    cases Result.ok_injective entered
    rfl

private theorem run_keeps_store_data {Env : Type} (state : Metering.State StoreHost) (wire : Wire Env)
    (ledger : LedgerCell) (reply : Reply) (next : Metering.State StoreHost)
    (ran : run state wrapFuelError wire (getterHost ledger) ledger = .ok (reply, next)) :
    next.caller.ctx.store.data = state.caller.ctx.store.data := by
  cases entered : Metering.enter state wrapFuelError using Result.cases with
  | vis | div => simp [run, entered] at ran
  | ret entry =>
    cases status : entry.result with
    | error error =>
      rw [run_stops_on_entry_error state wrapFuelError wire (getterHost ledger) ledger entry entered status] at ran
      cases Result.ok_injective ran
      exact entry_keeps_store_data state entry entered
    | ok result =>
      cases result
      obtain ⟨_, _, accepted⟩ :=
        run_refills_from_charged_cell state wrapFuelError wire (getterHost ledger) ledger entry entered status
      rw [accepted] at ran
      cases Result.ok_injective ran
      rfl

/-- A returned receipt updates the shared allocation's budget payload and
    carries forward the receipt's Wasmi store and caller metadata. -/
theorem runShared_writeback {Env : Type} (caller : Caller) (wire : Wire Env)
    (live : 0 < caller.ctx.store.data.strong)
    (room : caller.ctx.store.data.strong + NativeDispatchRc.Pinned.cloneStep < 2^NativeDispatchRc.Pinned.pointerWidth)
    (reply : Reply) (next : Metering.State StoreHost)
    (ran : let ledger := ledgerCell caller.ctx.store.data
      run (meteringState caller) wrapFuelError wire (getterHost ledger) ledger = .ok (reply, next)) :
    ∃ final, runShared caller wire = .ok (reply, final) ∧
      final.ctx.store = { next.caller.ctx.store with data := writeBudget caller.ctx.store.data next.cell } ∧
      final.«instance» = next.caller.«instance» ∧
      next.caller.ctx.store.data = caller.ctx.store.data ∧
      NativeDispatchRc.hostLocations final.ctx.store.data = NativeDispatchRc.hostLocations caller.ctx.store.data ∧
      final.ctx.store.data.strong = caller.ctx.store.data.strong ∧
      final.ctx.store.data.payload.budget.strong = caller.ctx.store.data.payload.budget.strong ∧
      budgetCell final.ctx.store.data = next.cell ∧
      ledgerCell final.ctx.store.data = ledgerCell caller.ctx.store.data := by
  dsimp only at ran
  rw [runShared_definition caller wire live room, ran, bind_ok]
  exact ⟨_, rfl, rfl, rfl, run_keeps_store_data _ wire _ reply next ran, rfl, rfl, rfl, rfl, rfl⟩

def observeShared {σ : Type} (guest : σ) (result : Result (Reply × Caller)) :
    Result (Reply × ImportDispatch.MeteredState σ) := do
  let (reply, caller) ← result
  .ok (reply, projectState (meteringState caller) guest)

theorem observeShared_matches_receipts {Env σ : Type} (caller : Caller) (wire : Wire Env) (guest : σ)
    (live : 0 < caller.ctx.store.data.strong)
    (room : caller.ctx.store.data.strong + NativeDispatchRc.Pinned.cloneStep < 2^NativeDispatchRc.Pinned.pointerWidth) :
    let ledger := ledgerCell caller.ctx.store.data
    observeShared guest (runShared caller wire) =
      observeRun guest (run (meteringState caller) wrapFuelError wire (getterHost ledger) ledger) := by
  dsimp only
  rw [runShared_definition caller wire live room]
  simp only [observeShared, observeRun, Aeneas.Std.bind_assoc]
  apply congrArg (Aeneas.Std.bind _)
  funext result
  rcases result with ⟨reply, next⟩
  change Aeneas.Std.bind (Result.ok (reply, replaceStoreHost next.caller
    (writeBudget caller.ctx.store.data next.cell))) _ = _
  rw [bind_ok]
  rfl

theorem extracted_dispatcher_matches_shared_host {Env : Type} (caller : Caller) (wire : Wire Env)
    (guest : Option LedgerContext.Info) (enabled : meteringEnabled caller.ctx.store)
    (idle : (budgetCell caller.ctx.store.data).borrowCount = 0)
    (live : 0 < caller.ctx.store.data.strong)
    (room : caller.ctx.store.data.strong + NativeDispatchRc.Pinned.cloneStep < 2^NativeDispatchRc.Pinned.pointerWidth) :
    observeExtractedVersion (meteringState caller) (ledgerCell caller.ctx.store.data) guest =
      observeShared guest (runShared caller wire) := by
  rw [observeShared_matches_receipts caller wire guest live room]
  exact extracted_dispatcher_matches (meteringState caller) wire _ _ guest enabled idle

def SharedFixtureProperty (core : Wasm.Module) : Prop :=
  LinkAcceptsLedgerVersion core ∧ VM.instantiate core = .ok {} ∧
  ∀ {Env : Type} (caller : Caller) (wire : Wire Env) (guest : Option LedgerContext.Info)
    (fallback : VM.Host LedgerVmState),
    meteringEnabled caller.ctx.store → (budgetCell caller.ctx.store.data).borrowCount = 0 →
    0 < caller.ctx.store.data.strong →
    caller.ctx.store.data.strong + NativeDispatchRc.Pinned.cloneStep < 2^NativeDispatchRc.Pinned.pointerWidth →
    let state := meteringState caller
    let ledger := ledgerCell caller.ctx.store.data
    let costs := NativeBudget.Bridge.schedule state.cell.contents
    ∃ reply final,
      runShared caller wire = .ok (reply, final) ∧
      NativeDispatchRc.hostLocations final.ctx.store.data = NativeDispatchRc.hostLocations caller.ctx.store.data ∧
      final.ctx.store.data.strong = caller.ctx.store.data.strong ∧
      final.ctx.store.data.payload.budget.strong = caller.ctx.store.data.payload.budget.strong ∧
      ledgerCell final.ctx.store.data = ledger ∧
      observeExtractedVersion state ledger guest = .ok (reply, projectState (meteringState final) guest) ∧
      VM.runExportOnInstance core {} (ledgerVersionHost costs ledger fallback) (projectState state guest) "run" #[] 3 =
        (reply.map (fun word => some (.i64 word)), projectState (meteringState final) guest)

theorem fixture_shared_native_result :
    Artifact.Satisfies ArtifactBytes.bytes 30 SharedFixtureProperty := by
  obtain ⟨loaded, linked, initialized, fixture⟩ := fixture_native_result
  refine ⟨loaded, linked, initialized, ?_⟩
  intro Env caller wire guest fallback enabled idle live room
  let state := meteringState caller
  let ledger := ledgerCell caller.ctx.store.data
  obtain ⟨reply, projected, receipts, extracted, vm⟩ :=
    fixture state wire (getterHost ledger) ledger guest fallback enabled idle
  cases ran : run state wrapFuelError wire (getterHost ledger) ledger using Result.cases with
  | vis | div => simp [observeRun, ran] at receipts
  | ret next =>
    rcases next with ⟨nativeReply, nativeNext⟩
    have receipts' : Result.ok (nativeReply, projectState nativeNext guest) = Result.ok (reply, projected) := by
      simpa [observeRun, ran] using receipts
    have agrees := Result.ok_injective receipts'
    have receipt := runShared_writeback caller wire live room nativeReply nativeNext ran
    obtain ⟨final, finalRun, _, _, _, locations, count, budgetCount, _, restored⟩ := receipt
    have matchShared := observeShared_matches_receipts caller wire guest live room
    dsimp only at matchShared
    rw [finalRun, show run (meteringState caller) wrapFuelError wire (getterHost ledger) ledger = _ from ran] at matchShared
    have shared : (nativeReply, projectState (meteringState final) guest) =
        (nativeReply, projectState nativeNext guest) :=
      Result.ok_injective (by simpa [observeShared, observeRun] using matchShared)
    have equal : (nativeReply, projectState (meteringState final) guest) = (reply, projected) :=
      shared.trans agrees
    exact ⟨nativeReply, final, finalRun, locations, count, budgetCount, restored,
      extracted.trans (congrArg Result.ok equal.symm), by cases equal; exact vm⟩

end NativeDispatchX2.SharedHost

#audit_soroban_theorem NativeDispatchX2.SharedHost.runShared_writeback
#audit_soroban_theorem NativeDispatchX2.SharedHost.observeShared_matches_receipts
#audit_soroban_theorem NativeDispatchX2.SharedHost.extracted_dispatcher_matches_shared_host
#audit_soroban_artifact_theorem NativeDispatchX2.SharedHost.fixture_shared_native_result for NativeDispatchX2.ArtifactBytes.bytes
