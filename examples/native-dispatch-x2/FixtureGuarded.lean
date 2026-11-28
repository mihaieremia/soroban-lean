import NativeDispatchX2.FixturePreflight
import NativeDispatchX2.InvocationPhases

namespace NativeDispatchX2.FixtureGuarded

open Aeneas.Std
open SorobanLean Host Wasm
open NativeBudget.Bridge (schedule)
open NativeDispatchX2.SharedHost (budgetCell ledgerCell writeBudget)
open NativeDispatchX2.InvocationArguments (argumentCharges runCharges)
open NativeDispatchX2.InvocationPhases (guardedMeteredFixture guarded_metered_fixture_matches)
open NativeDispatchX2.FixtureInvocationModel (observe project)
open NativeDispatchX2.FixtureRawInvocation (invokeRawFixture modelRawFixture)
open NativeDispatchX2.FinalSettlement (ExportResult settlementWord)
open NativeDispatchX2.FinalSettlementModel (observeReply)
open NativeDispatchX2.WasmiAddress (CodeMap StoreArenas)
open NativeDispatchX2.WasmiCall (WasmiInstance WasmiStore)
open NativeWasmiFuel.Bridge (budgetCounters meteringEnabled)
open NativeWasmiHostCall (Callback Word)

/-- Run the exact nullary fixture under the successful export projection.
The cell models the native Store allocation and carries its borrow counter. -/
def guardedRawFixture {Env : Type} (arena : StoreArenas WasmiStore) (code : CodeMap)
    (cell : StoreBorrow.Cell WasmiStore) (wire : Wire Env) (instances : Nat → WasmiInstance)
    (outside : Callback WasmiStore) (spare : List Word) (recursion maximum : Nat) :
    Result (ExportResult × StoreBorrow.Cell WasmiStore) :=
  let (status, budget) := runCharges (budgetCell cell.store.data) (argumentCharges 0#u64)
  let next := { cell with store := { cell.store with data := writeBudget cell.store.data budget } }
  match status with
  | .Err error => .ok (.Err (settlementWord (Metering.wrapBudgetError error)), next)
  | .Ok () => guardedMeteredFixture arena code next wire instances outside spare recursion maximum

theorem guarded_raw_matches {Env : Type} (arena : StoreArenas WasmiStore) (code : CodeMap)
    (store : WasmiStore) (wire : Wire Env) (instances : Nat → WasmiInstance)
    (outside : Callback WasmiStore) (spare : List Word) (recursion maximum : Nat)
    (enabled : meteringEnabled store) (idle : (budgetCell store.data).borrowCount = 0)
    (clean : budgetCounters store.inner.fuel = {}) :
    guardedRawFixture arena code ⟨0, store⟩ wire instances outside spare recursion maximum =
      Aeneas.Std.bind (invokeRawFixture arena code store (.ok ()) (.ok ()) wire instances outside spare
        recursion maximum) (fun (reply, final) => .ok (reply, ⟨0, final⟩)) := by
  let cell := budgetCell store.data
  let charges := argumentCharges 0#u64
  have projected := InvocationArguments.argument_vector_charges_match 0#u64 cell idle
  rcases charged : runCharges cell charges with ⟨status, budget⟩
  have released : budget.borrowCount = 0 := by
    have flag : (runCharges cell charges).2.borrowCount = 0 := projected.2.2.2
    rw [charged] at flag
    exact flag
  unfold guardedRawFixture invokeRawFixture
  rw [show runCharges (budgetCell store.data) (argumentCharges 0#u64) = (status, budget) from charged]
  cases status with
  | Err error => simp only [bind_ok]
  | Ok accepted =>
    cases accepted
    exact guarded_metered_fixture_matches arena code {store with data := writeBudget store.data budget}
      wire instances outside spare recursion maximum enabled released clean

/-- For the exact exported program, the same initial live Host and idle Store
produce the modeled result and meter, and release all of the mutable borrows. -/
theorem exact_fixture_with_guards :
    Artifact.Satisfies ArtifactBytes.bytes 30 (fun core =>
      WasmiAddress.fixtureShape core ∧ NativeX2Preflight.FixtureProperty core ∧
      ∀ {Env : Type} (arena : StoreArenas WasmiStore) (code : CodeMap) (store : WasmiStore)
        (wire : Wire Env) (instances : Nat → WasmiInstance)
        (outside : Callback WasmiStore) (guest : Option LedgerContext.Info) (spare : List Word)
        (recursion maximum : Nat),
        0 < recursion → 1 ≤ maximum → meteringEnabled store → (budgetCell store.data).borrowCount = 0 →
        budgetCounters store.inner.fuel = {} → 0 < store.data.strong →
        store.data.strong + NativeDispatchRc.Pinned.cloneStep < 2 ^ NativeDispatchRc.Pinned.pointerWidth →
        ∃ reply final,
          guardedRawFixture arena code ⟨0, store⟩ wire instances outside spare recursion maximum =
            .ok (reply, ⟨0, final⟩) ∧
          modelRawFixture (project guest store) (schedule (budgetCell store.data).contents)
            (ledgerCell store.data) (.ok ()) (.ok ()) = .ok (observeReply reply, project guest final)) := by
  obtain ⟨loaded, shape, preflight, ran⟩ := FixturePreflight.exact_fixture_with_preflight
  refine ⟨loaded, shape, preflight, ?_⟩
  intro Env arena code store wire instances outside guest spare recursion maximum
    callRoom valueRoom enabled idle clean live room
  obtain ⟨result, observed, modeled⟩ := ran arena code store (.ok ()) wire instances outside guest spare
    recursion maximum callRoom valueRoom enabled idle clean live room
  rw [FixturePreflight.invokeWithPreflight, FixturePreflight.projected_preflight_resolves loaded.core preflight,
    bind_ok] at observed
  let raw := invokeRawFixture arena code store (.ok ()) (.ok ()) wire instances outside spare recursion maximum
  change observe guest raw = .ok result at observed
  have guarded := guarded_raw_matches arena code store wire instances outside spare recursion maximum enabled idle clean
  change _ = Aeneas.Std.bind raw _ at guarded
  cases returned : raw using Result.cases with
  | vis | div => simp [observe, returned] at observed
  | ret pair =>
    rcases pair with ⟨reply, final⟩
    rw [returned, bind_ok] at guarded
    simp only [observe, returned, bind_ok] at observed
    exact ⟨reply, final, guarded, modeled.trans observed.symm⟩

end NativeDispatchX2.FixtureGuarded

#audit_soroban_theorem NativeDispatchX2.FixtureGuarded.guarded_raw_matches
#audit_soroban_artifact_theorem NativeDispatchX2.FixtureGuarded.exact_fixture_with_guards for NativeDispatchX2.ArtifactBytes.bytes
