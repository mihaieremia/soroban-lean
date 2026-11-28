import NativeDispatchX2.FixtureGuarded
import NativeWasmiDynamicAdmission.Bridge

namespace NativeDispatchX2.FixtureDynamicAdmission

open Aeneas.Std
open SorobanLean Host Wasm
open NativeBudget.Bridge (schedule)
open NativeDispatchX2.SharedHost (budgetCell ledgerCell)
open NativeDispatchX2.FixtureInvocationModel (project)
open NativeDispatchX2.FixtureRawInvocation (modelRawFixture)
open NativeDispatchX2.FixtureGuarded (guardedRawFixture)
open NativeDispatchX2.FinalSettlementModel (observeReply)
open NativeDispatchX2.WasmiAddress (CodeMap StoreArenas)
open NativeDispatchX2.WasmiCall (WasmiInstance WasmiStore)
open NativeWasmiFuel.Bridge (budgetCounters meteringEnabled)
open NativeWasmiHostCall (Callback Word)
open NativeWasmiDynamicAdmission (Slot verify)

theorem result_slot_initialized (core : Module) (checked : NativeWasmiDynamicAdmission.FixtureProperty core)
    (prior : Slot) : verify [] [.i64] [] [prior] = .ok (.Ok (), [.i64 0]) := by
  obtain ⟨_, ty, _, rfl, initialized⟩ := checked
  exact initialized prior

/-- The dynamic call validates the same decoded export and prepares one i64
result slot. With the admitted root frame and live Store projection, the
guarded execution returns the modeled result, budget, and fuel. -/
theorem exact_fixture_admitted_and_guarded :
    Artifact.Satisfies ArtifactBytes.bytes 30 (fun core =>
      WasmiAddress.fixtureShape core ∧ NativeX2Preflight.FixtureProperty core ∧
      NativeWasmiDynamicAdmission.FixtureProperty core ∧
      ∀ {Env : Type} (arena : StoreArenas WasmiStore) (code : CodeMap) (store : WasmiStore)
        (wire : Wire Env) (instances : Nat → WasmiInstance)
        (outside : Callback WasmiStore) (guest : Option LedgerContext.Info) (spare : List Word)
        (recursion maximum : Nat) (prior : Slot),
        0 < recursion → 1 ≤ maximum → meteringEnabled store → (budgetCell store.data).borrowCount = 0 →
        budgetCounters store.inner.fuel = {} → 0 < store.data.strong →
        store.data.strong + NativeDispatchRc.Pinned.cloneStep < 2 ^ NativeDispatchRc.Pinned.pointerWidth →
        ∃ reply final,
          verify [] [.i64] [] [prior] = .ok (.Ok (), [.i64 0]) ∧
          guardedRawFixture arena code ⟨0, store⟩ wire instances outside spare recursion maximum =
            .ok (reply, ⟨0, final⟩) ∧
          modelRawFixture (project guest store) (schedule (budgetCell store.data).contents)
            (ledgerCell store.data) (.ok ()) (.ok ()) = .ok (observeReply reply, project guest final)) := by
  obtain ⟨loaded, shape, preflight, ran⟩ := FixtureGuarded.exact_fixture_with_guards
  obtain ⟨resolved, admission⟩ := NativeWasmiDynamicAdmission.exact_fixture_initializes_i64
  have same : loaded.core = resolved.core := Except.ok.inj (loaded.decoded.symm.trans resolved.decoded)
  have checked : NativeWasmiDynamicAdmission.FixtureProperty loaded.core := same.symm ▸ admission
  refine ⟨loaded, shape, preflight, checked, ?_⟩
  intro Env arena code store wire instances outside guest spare recursion maximum prior
    callRoom valueRoom enabled idle clean live room
  obtain ⟨reply, final, guarded, modeled⟩ := ran arena code store wire instances outside guest spare
    recursion maximum callRoom valueRoom enabled idle clean live room
  exact ⟨reply, final, result_slot_initialized loaded.core checked prior, guarded, modeled⟩

end NativeDispatchX2.FixtureDynamicAdmission

#audit_soroban_theorem NativeDispatchX2.FixtureDynamicAdmission.result_slot_initialized
#audit_soroban_artifact_theorem NativeDispatchX2.FixtureDynamicAdmission.exact_fixture_admitted_and_guarded for NativeDispatchX2.ArtifactBytes.bytes
