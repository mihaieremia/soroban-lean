import NativeDispatchX2.InvocationArguments
import NativeDispatchX2.FixtureInvocationEntry

namespace NativeDispatchX2.FixtureRawInvocation

open Aeneas.Std
open SorobanLean Host Budget Wasm
open NativeBudget.Bridge (meter ofMeterResult schedule)
open NativeDispatchX2.SharedHost (budgetCell ledgerCell writeBudget)
open NativeDispatchX2.InvocationArguments (argumentCharges modelCharges runCharges)
open NativeDispatchX2.InvocationEntry (Gate)
open NativeDispatchX2.FixtureInvocationModel (observe project)
open NativeDispatchX2.FixtureInvocationEntry (invokeFromEntry modelFromEntry model_from_entry_returns)
open NativeDispatchX2.FinalSettlementModel (Reply meterErrorWord meter_error_word_matches)
open NativeDispatchX2.WasmiAddress (CodeMap StoreArenas)
open NativeDispatchX2.WasmiCall (WasmiInstance WasmiStore)
open NativeWasmiFuel.Bridge (budgetCounters meteringEnabled)
open NativeWasmiHostCall (Callback Word)

/-- The raw fixture has no guest inputs. Argument collection is empty, but
native entry still charges the vector header, allocation, and element copy. -/
def invokeRawFixture {Env : Type} (arena : StoreArenas WasmiStore) (code : CodeMap)
    (store : WasmiStore) (preflight borrowed : Gate) (wire : Wire Env)
    (instances : Nat → WasmiInstance) (outside : Callback WasmiStore)
    (spare : List Word) (recursion maximum : Nat) : Result (FinalSettlement.ExportResult × WasmiStore) :=
  let (status, budget) := runCharges (budgetCell store.data) (argumentCharges 0#u64)
  let next := { store with data := writeBudget store.data budget }
  match status with
  | .Err error => .ok (.Err (FinalSettlement.settlementWord (Metering.wrapBudgetError error)), next)
  | .Ok () => invokeFromEntry arena code next preflight borrowed wire instances outside spare recursion maximum

def modelRawFixture (initial : LedgerVmState) (costs : Schedule)
    (ledger : SharedHost.LedgerCell) (preflight borrowed : Gate) : Result (Reply × LedgerVmState) :=
  let (status, meter) := modelCharges costs initial.meter (argumentCharges 0#u64)
  let next := { initial with meter }
  match status with
  | .error cause => .ok (.error (meterErrorWord cause), next)
  | .ok () => modelFromEntry next costs ledger preflight borrowed

private theorem model_raw_returns (initial : LedgerVmState) (costs : Schedule)
    (ledger : SharedHost.LedgerCell) (preflight borrowed : Gate) :
    ∃ result, modelRawFixture initial costs ledger preflight borrowed = .ok result := by
  unfold modelRawFixture
  rcases modelCharges costs initial.meter (argumentCharges 0#u64) with ⟨status, next⟩
  cases status with
  | error cause => exact ⟨_, rfl⟩
  | ok accepted =>
    cases accepted
    exact model_from_entry_returns _ costs ledger preflight borrowed

theorem raw_fixture_matches {Env : Type} (arena : StoreArenas WasmiStore) (code : CodeMap)
    (store : WasmiStore) (preflight borrowed : Gate) (wire : Wire Env) (instances : Nat → WasmiInstance)
    (outside : Callback WasmiStore) (guest : Option LedgerContext.Info) (spare : List Word)
    (recursion maximum : Nat) (callRoom : 0 < recursion) (valueRoom : 1 ≤ maximum)
    (enabled : meteringEnabled store) (idle : (budgetCell store.data).borrowCount = 0)
    (clean : budgetCounters store.inner.fuel = {}) (live : 0 < store.data.strong)
    (room : store.data.strong + NativeDispatchRc.Pinned.cloneStep < 2 ^ NativeDispatchRc.Pinned.pointerWidth) :
    observe guest (invokeRawFixture arena code store preflight borrowed wire instances outside spare
      recursion maximum) =
      modelRawFixture (project guest store) (schedule (budgetCell store.data).contents)
        (ledgerCell store.data) preflight borrowed := by
  let cell := budgetCell store.data
  let charges := argumentCharges 0#u64
  let costs := schedule cell.contents
  let initial := project guest store
  rcases native : runCharges cell charges with ⟨status, budget⟩
  rcases modeled : modelCharges costs initial.meter charges with ⟨expected, next⟩
  have projection := InvocationArguments.argument_vector_charges_match 0#u64 cell idle
  change (runCharges cell charges).1 = ofMeterResult (modelCharges costs initial.meter charges).1 ∧
    meter (runCharges cell charges).2.contents = (modelCharges costs initial.meter charges).2 ∧ _ at projection
  rw [native, modeled] at projection
  obtain ⟨mapped, written, stable, released⟩ := projection
  let final := { store with data := writeBudget store.data budget }
  have projected : project guest final = { initial with meter := next } := by
    change ImportDispatch.MeteredState.mk (meter budget.contents) initial.fuel guest = _
    change meter budget.contents = next at written
    rw [written]
    rfl
  unfold invokeRawFixture modelRawFixture
  rw [show runCharges (budgetCell store.data) (argumentCharges 0#u64) = (status, budget) from native,
    show modelCharges (schedule cell.contents) initial.meter charges = (expected, next) from modeled]
  change status = ofMeterResult expected at mapped
  cases expected with
  | error cause =>
    let error := match ofMeterResult (.error cause) with
      | .Err error => error
      | .Ok () => NativeBudget.Bridge.failedBorrow
    have encoded : ofMeterResult (.error cause) = .Err error := by cases cause <;> rfl
    rw [mapped, encoded]
    have word := meter_error_word_matches cause error encoded
    change observe guest (.ok (.Err (FinalSettlement.settlementWord (Metering.wrapBudgetError error)), final)) = _
    simp only [observe, bind_ok, FinalSettlementModel.observeReply]
    rw [word, projected]
  | ok accepted =>
    cases accepted
    rw [mapped]
    change observe guest (invokeFromEntry arena code final preflight borrowed wire instances outside spare
      recursion maximum) = _
    have corresponded := FixtureInvocationEntry.from_entry_matches arena code final preflight borrowed
      wire instances outside guest spare recursion maximum callRoom valueRoom enabled released clean live room
    change _ = modelFromEntry (project guest final) (schedule budget.contents)
      (ledgerCell store.data) preflight borrowed at corresponded
    rw [projected, stable] at corresponded
    exact corresponded

theorem exact_fixture_raw_invocation :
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
          observe guest (invokeRawFixture arena code store preflight borrowed wire instances outside spare
            recursion maximum) = .ok result ∧
          modelRawFixture (project guest store) (schedule (budgetCell store.data).contents)
            (ledgerCell store.data) preflight borrowed = .ok result) := by
  obtain ⟨loaded, shape⟩ := WasmiAddress.exact_fixture_shape
  refine ⟨loaded, shape, ?_⟩
  intro Env arena code store preflight borrowed wire instances outside guest spare recursion maximum
    callRoom valueRoom enabled idle clean live room
  obtain ⟨result, modeled⟩ := model_raw_returns (project guest store)
    (schedule (budgetCell store.data).contents) (ledgerCell store.data) preflight borrowed
  exact ⟨result, (raw_fixture_matches arena code store preflight borrowed wire instances outside guest spare
    recursion maximum callRoom valueRoom enabled idle clean live room).trans modeled, modeled⟩

end NativeDispatchX2.FixtureRawInvocation

#audit_soroban_theorem NativeDispatchX2.FixtureRawInvocation.raw_fixture_matches
#audit_soroban_artifact_theorem NativeDispatchX2.FixtureRawInvocation.exact_fixture_raw_invocation for NativeDispatchX2.ArtifactBytes.bytes
