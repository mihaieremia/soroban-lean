import NativeDispatchX2.InvocationEntry
import NativeDispatchX2.FixtureInvocationModel

namespace NativeDispatchX2.FixtureInvocationEntry

open Aeneas.Std
open SorobanLean Host Budget Wasm
open NativeBudget.Bridge (meter ofMeterResult schedule)
open NativeDispatchX2.SharedHost (budgetCell ledgerCell meteringState)
open NativeDispatchX2.FinalSettlementModel (Reply meterErrorWord meter_error_word_matches)
open NativeDispatchX2.FixtureInvocation (invokeFixture)
open NativeDispatchX2.FixtureInvocationModel (modelInvocation model_invocation_returns observe project)
open NativeDispatchX2.InvocationEntry (Gate afterCharge charge charge_matches enterShared invokeVmFunction
  shared_entry_clean)
open NativeDispatchX2.WasmiAddress (CodeMap StoreArenas)
open NativeDispatchX2.WasmiCall (WasmiInstance WasmiStore)
open NativeWasmiFuel.Bridge (budgetCounters meteringEnabled)
open NativeWasmiHostCall (Callback Word)

def invokeFromEntry {Env : Type} (arena : StoreArenas WasmiStore) (code : CodeMap)
    (store : WasmiStore) (preflight borrowed : Gate) (wire : Wire Env)
    (instances : Nat → WasmiInstance) (outside : Callback WasmiStore)
    (spare : List Word) (recursion maximum : Nat) :
    Result (FinalSettlement.ExportResult × WasmiStore) :=
  Aeneas.Std.bind (enterShared ⟨⟨store⟩, none⟩ preflight borrowed) (fun (entry, caller) =>
    match entry with
    | .error word => .ok (.Err ⟨word⟩, caller.ctx.store)
    | .ok () => invokeFixture arena code caller.ctx.store wire instances outside spare recursion maximum)

/-- Apply the charge and refill before entering the artifact. Export preflight
and the mutable borrow for refill supply the result of their native gates. -/
def modelFromEntry (initial : LedgerVmState) (costs : Schedule)
    (ledger : SharedHost.LedgerCell) (preflight borrowed : Gate) : Result (Reply × LedgerVmState) :=
  let (status, meter) := bulkCharge costs initial.meter invokeVmFunction 1 none
  let charged := { initial with meter }
  match status with
  | .error cause => .ok (.error (meterErrorWord cause), charged)
  | .ok () =>
    match preflight, borrowed with
    | .error word, _ | .ok (), .error word => .ok (.error word, charged)
    | .ok (), .ok () =>
      modelInvocation { charged with fuel := { total := availableWasmiFuel costs meter } } costs ledger

theorem model_from_entry_returns (initial : LedgerVmState) (costs : Schedule)
    (ledger : SharedHost.LedgerCell) (preflight borrowed : Gate) :
    ∃ result, modelFromEntry initial costs ledger preflight borrowed = .ok result := by
  unfold modelFromEntry
  rcases bulkCharge costs initial.meter invokeVmFunction 1 none with ⟨status, next⟩
  cases status with
  | error cause => exact ⟨_, rfl⟩
  | ok passed =>
    cases passed
    cases preflight with
    | error word => exact ⟨_, rfl⟩
    | ok passed =>
      cases passed
      cases borrowed with
      | error word => exact ⟨_, rfl⟩
      | ok passed =>
        cases passed
        exact model_invocation_returns _ costs ledger

private theorem early_reply {Env : Type} (arena : StoreArenas WasmiStore) (code : CodeMap)
    (store : WasmiStore) (preflight borrowed : Gate) (wire : Wire Env)
    (instances : Nat → WasmiInstance) (outside : Callback WasmiStore)
    (guest : Option LedgerContext.Info) (spare : List Word) (recursion maximum : Nat)
    (word : Word) (next : Meter)
    (stopped : let state := meteringState ⟨⟨store⟩, none⟩
      InvocationEntry.enter state preflight borrowed = .ok (.error word, afterCharge state))
    (charged : meter (charge (budgetCell store.data)).cell.contents = next) :
    observe guest (invokeFromEntry arena code store preflight borrowed wire instances outside spare
      recursion maximum) = .ok (.error word, { project guest store with meter := next }) := by
  let caller : SharedHost.Caller := ⟨⟨store⟩, none⟩
  let final := {store with data := SharedHost.writeBudget store.data (charge (budgetCell store.data)).cell}
  have entered : enterShared caller preflight borrowed =
      .ok (.error word, ⟨⟨final⟩, none⟩) := by
    change Aeneas.Std.bind (InvocationEntry.enter (meteringState caller) preflight borrowed) _ = _
    rw [stopped, bind_ok]
    rfl
  unfold invokeFromEntry
  change observe guest (Aeneas.Std.bind (enterShared caller preflight borrowed) _) = _
  rw [entered, bind_ok]
  change observe guest (.ok (.Err ⟨word⟩, final)) = _
  simp only [observe, bind_ok, Result.ok.injEq, Prod.mk.injEq, FinalSettlementModel.observeReply, true_and]
  change ImportDispatch.MeteredState.mk (meter (charge (budgetCell store.data)).cell.contents)
    (project guest store).fuel guest = _
  rw [charged]
  rfl

theorem from_entry_matches {Env : Type} (arena : StoreArenas WasmiStore) (code : CodeMap)
    (store : WasmiStore) (preflight borrowed : Gate) (wire : Wire Env) (instances : Nat → WasmiInstance)
    (outside : Callback WasmiStore) (guest : Option LedgerContext.Info) (spare : List Word)
    (recursion maximum : Nat) (callRoom : 0 < recursion) (valueRoom : 1 ≤ maximum)
    (enabled : meteringEnabled store) (idle : (budgetCell store.data).borrowCount = 0)
    (clean : budgetCounters store.inner.fuel = {}) (live : 0 < store.data.strong)
    (room : store.data.strong + NativeDispatchRc.Pinned.cloneStep < 2 ^ NativeDispatchRc.Pinned.pointerWidth) :
    observe guest (invokeFromEntry arena code store preflight borrowed wire instances outside spare
      recursion maximum) =
      modelFromEntry (project guest store) (schedule (budgetCell store.data).contents)
        (ledgerCell store.data) preflight borrowed := by
  let caller : SharedHost.Caller := ⟨⟨store⟩, none⟩
  let cell := budgetCell store.data
  let costs := schedule cell.contents
  let initial := project guest store
  rcases charged : bulkCharge costs initial.meter invokeVmFunction 1 none with ⟨status, next⟩
  have projection := charge_matches cell idle
  change (charge cell).result = ofMeterResult (bulkCharge costs initial.meter invokeVmFunction 1 none).1 ∧
    meter (charge cell).cell.contents = (bulkCharge costs initial.meter invokeVmFunction 1 none).2 ∧ _ at projection
  rw [charged] at projection
  obtain ⟨nativeStatus, nativeMeter, _, _⟩ := projection
  unfold modelFromEntry
  rw [show bulkCharge (schedule (budgetCell store.data).contents) (project guest store).meter
    invokeVmFunction 1 none = (status, next) from charged]
  cases status with
  | error cause =>
    let error := match ofMeterResult (.error cause) with
      | .Err error => error
      | .Ok () => NativeBudget.Bridge.failedBorrow
    have mapped : ofMeterResult (.error cause) = .Err error := by cases cause <;> rfl
    have rejected : (charge cell).result = .Err error := nativeStatus.trans mapped
    have entry := InvocationEntry.enter_charge_failure (meteringState caller) preflight borrowed error rejected
    have encoded := meter_error_word_matches cause error mapped
    have reply := early_reply arena code store preflight borrowed wire instances outside guest spare
      recursion maximum _ next entry nativeMeter
    change _ = Result.ok ((.error (FinalSettlement.settlementWord (Metering.wrapBudgetError error)).bv : Reply), _) at reply
    rw [encoded] at reply
    exact reply
  | ok accepted =>
    cases accepted
    have admitted : (charge cell).result = .Ok () := nativeStatus
    cases preflight with
    | error word =>
      have entry := InvocationEntry.enter_preflight_failure (meteringState caller) borrowed word admitted
      exact early_reply arena code store (.error word) borrowed wire instances outside guest spare
        recursion maximum word next entry nativeMeter
    | ok passed =>
      cases passed
      cases borrowed with
      | error word =>
        have entry := InvocationEntry.enter_borrow_failure (meteringState caller) word admitted
        exact early_reply arena code store (.ok ()) (.error word) wire instances outside guest spare
          recursion maximum word next entry nativeMeter
      | ok passed =>
        cases passed
        obtain ⟨final, entered, finalMeter, finalIdle, finalCosts, finalFuel, engine,
          _, finalStrong, _, finalLedger⟩ := shared_entry_clean caller enabled idle clean admitted
        change meter (budgetCell final.ctx.store.data).contents =
          (bulkCharge costs initial.meter invokeVmFunction 1 none).2 at finalMeter
        change budgetCounters final.ctx.store.inner.fuel =
          { total := availableWasmiFuel costs (bulkCharge costs initial.meter invokeVmFunction 1 none).2 } at finalFuel
        rw [charged] at finalMeter finalFuel
        have finalEnabled : meteringEnabled final.ctx.store := by
          unfold meteringEnabled
          rw [engine]
          exact enabled
        have view : project guest final.ctx.store =
            { initial with meter := next, fuel := { total := availableWasmiFuel costs next } } := by
          change ImportDispatch.MeteredState.mk (meter (budgetCell final.ctx.store.data).contents)
            (budgetCounters final.ctx.store.inner.fuel) guest = _
          rw [finalMeter, finalFuel]
          rfl
        have finalLive : 0 < final.ctx.store.data.strong := finalStrong.symm ▸ live
        have finalRoom : final.ctx.store.data.strong + NativeDispatchRc.Pinned.cloneStep <
            2 ^ NativeDispatchRc.Pinned.pointerWidth := finalStrong.symm ▸ room
        unfold invokeFromEntry
        change observe guest (Aeneas.Std.bind (enterShared caller (.ok ()) (.ok ())) _) = _
        rw [entered, bind_ok]
        change observe guest (invokeFixture arena code final.ctx.store wire instances outside spare recursion maximum) = _
        rw [FixtureInvocationModel.fixture_matches_model arena code final.ctx.store wire instances outside guest
          spare recursion maximum callRoom valueRoom finalEnabled finalIdle finalLive finalRoom, view, finalCosts, finalLedger]

theorem exact_fixture_from_entry :
    Artifact.Satisfies ArtifactBytes.bytes 30 (fun core =>
      WasmiAddress.fixtureShape core ∧
      ∀ {Env : Type} (arena : StoreArenas WasmiStore) (code : CodeMap) (store : WasmiStore)
        (preflight borrowed : Gate) (wire : Wire Env) (instances : Nat → WasmiInstance)
        (outside : Callback WasmiStore) (guest : Option LedgerContext.Info) (spare : List Word)
        (recursion maximum : Nat),
        0 < recursion → 1 ≤ maximum → meteringEnabled store → (budgetCell store.data).borrowCount = 0 →
        budgetCounters store.inner.fuel = {} → 0 < store.data.strong →
        store.data.strong + NativeDispatchRc.Pinned.cloneStep < 2 ^ NativeDispatchRc.Pinned.pointerWidth →
        ∃ result,
          observe guest (invokeFromEntry arena code store preflight borrowed wire instances outside spare
            recursion maximum) = .ok result ∧
          modelFromEntry (project guest store) (schedule (budgetCell store.data).contents)
            (ledgerCell store.data) preflight borrowed = .ok result) := by
  obtain ⟨loaded, shape⟩ := WasmiAddress.exact_fixture_shape
  refine ⟨loaded, shape, ?_⟩
  intro Env arena code store preflight borrowed wire instances outside guest spare recursion maximum
    callRoom valueRoom enabled idle clean live room
  obtain ⟨result, modeled⟩ := model_from_entry_returns (project guest store)
    (schedule (budgetCell store.data).contents) (ledgerCell store.data) preflight borrowed
  exact ⟨result, (from_entry_matches arena code store preflight borrowed wire instances outside guest spare
    recursion maximum callRoom valueRoom enabled idle clean live room).trans modeled, modeled⟩

end NativeDispatchX2.FixtureInvocationEntry

#audit_soroban_theorem NativeDispatchX2.FixtureInvocationEntry.model_from_entry_returns
#audit_soroban_theorem NativeDispatchX2.FixtureInvocationEntry.from_entry_matches
#audit_soroban_artifact_theorem NativeDispatchX2.FixtureInvocationEntry.exact_fixture_from_entry for NativeDispatchX2.ArtifactBytes.bytes
