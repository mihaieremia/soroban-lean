import NativeDispatchX2.FixtureRawInvocation
import NativeX2Preflight.Bridge

namespace NativeDispatchX2.FixturePreflight

open Aeneas.Std
open SorobanLean Host Wasm
open NativeBudget.Bridge (schedule)
open NativeDispatchX2.SharedHost (budgetCell ledgerCell)
open NativeDispatchX2.InvocationEntry (Gate)
open NativeDispatchX2.FixtureInvocationModel (observe project)
open NativeDispatchX2.FixtureRawInvocation (invokeRawFixture modelRawFixture)
open NativeDispatchX2.WasmiAddress (CodeMap StoreArenas)
open NativeDispatchX2.WasmiCall (WasmiInstance WasmiStore)
open NativeWasmiFuel.Bridge (budgetCounters meteringEnabled)
open NativeWasmiHostCall (Callback Word)

/-- The raw invocation uses the extracted preflight for the chosen small
symbol under a successful native symbol conversion and shared store borrow. -/
def preflight (core : Module) : Result Gate :=
  Aeneas.Std.bind
    (NativeX2Preflight.Code.preflight (.Ok ()) (.Ok ()) (NativeX2Preflight.exportKind core "run") 0#usize false)
    (fun status => match status with
      | .Err error => .ok (.error error.bv)
      | .Ok mode => if mode = 1#u8 then .ok (.ok ()) else .fail .undef)

theorem projected_preflight_resolves (core : Module) (checked : NativeX2Preflight.FixtureProperty core) :
    preflight core = .ok (.ok ()) := by
  obtain ⟨_, _, _, _, accepted⟩ := checked
  rw [preflight, accepted false, bind_ok]
  rfl

def invokeWithPreflight {Env : Type} (core : Module) (arena : StoreArenas WasmiStore) (code : CodeMap)
    (store : WasmiStore) (borrowed : Gate) (wire : Wire Env) (instances : Nat → WasmiInstance)
    (outside : Callback WasmiStore) (spare : List Word) (recursion maximum : Nat) :
    Result (FinalSettlement.ExportResult × WasmiStore) :=
  Aeneas.Std.bind (preflight core) (fun resolved =>
    invokeRawFixture arena code store resolved borrowed wire instances outside spare recursion maximum)

/-- Decoding the same bytes provides both the Wasmi instantiation shape and
the extracted export decision. Only the remaining mutable borrow stays a gate. -/
theorem exact_fixture_with_preflight :
    Artifact.Satisfies ArtifactBytes.bytes 30 (fun core =>
      WasmiAddress.fixtureShape core ∧ NativeX2Preflight.FixtureProperty core ∧
      ∀ {Env : Type} (arena : StoreArenas WasmiStore) (code : CodeMap) (store : WasmiStore)
        (borrowed : Gate) (wire : Wire Env) (instances : Nat → WasmiInstance)
        (outside : Callback WasmiStore) (guest : Option LedgerContext.Info) (spare : List Word)
        (recursion maximum : Nat),
        0 < recursion → 1 ≤ maximum → meteringEnabled store → (budgetCell store.data).borrowCount = 0 →
        budgetCounters store.inner.fuel = {} → 0 < store.data.strong →
        store.data.strong + NativeDispatchRc.Pinned.cloneStep < 2 ^ NativeDispatchRc.Pinned.pointerWidth →
        ∃ result,
          observe guest (invokeWithPreflight core arena code store borrowed wire instances outside spare
            recursion maximum) = .ok result ∧
          modelRawFixture (project guest store) (schedule (budgetCell store.data).contents)
            (ledgerCell store.data) (.ok ()) borrowed = .ok result) := by
  obtain ⟨loaded, shape, ran⟩ := FixtureRawInvocation.exact_fixture_raw_invocation
  obtain ⟨resolved, preflightProof⟩ := NativeX2Preflight.fixture_preflight
  have same : loaded.core = resolved.core :=
    Except.ok.inj (loaded.decoded.symm.trans resolved.decoded)
  have checked : NativeX2Preflight.FixtureProperty loaded.core := same.symm ▸ preflightProof
  refine ⟨loaded, shape, checked, ?_⟩
  intro Env arena code store borrowed wire instances outside guest spare recursion maximum
    callRoom valueRoom enabled idle clean live room
  rw [invokeWithPreflight, projected_preflight_resolves loaded.core checked, bind_ok]
  exact ran arena code store (.ok ()) borrowed wire instances outside guest spare recursion maximum
    callRoom valueRoom enabled idle clean live room

end NativeDispatchX2.FixturePreflight

#audit_soroban_theorem NativeDispatchX2.FixturePreflight.projected_preflight_resolves
#audit_soroban_artifact_theorem NativeDispatchX2.FixturePreflight.exact_fixture_with_preflight for NativeDispatchX2.ArtifactBytes.bytes
