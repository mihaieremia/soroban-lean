import NativeDispatchX2.Invocation
import NativeDispatchX2.WasmiAddress
import NativeDispatchX2.ArtifactCall

namespace NativeDispatchX2.FixtureInvocation

open Aeneas.Std
open SorobanLean Wasm
open NativeDispatchX2.Invocation (admitted_block_calls invokeFromBlock invokeFromCall
  linked_root_call_settles rejected_block_settles settleStore)
open NativeDispatchX2.FinalSettlement (ExportResult pendingCall)
open NativeDispatchX2.SharedHost (budgetCell runShared)
open NativeDispatchX2.WasmiAddress (CodeMap StoreArenas fixture_ready instantiate prepareRun)
open NativeDispatchX2.WasmiCall (WasmiInstance WasmiStore callerView packStore trampoline unpackStore)
open NativeWasmiFuel.Bridge (meteringEnabled)
open NativeWasmiHostCall (Active Callback Word consumeBlock)

/-- Wasmi emits one block charge and then the imported Call. On a
successful Call the saved successor is the root Return(0,1). -/
def invokeFixture {Env : Type} (arena : StoreArenas WasmiStore) (code : CodeMap) (store : WasmiStore)
    (wire : Wire Env) (instances : Nat → WasmiInstance) (outside : Callback WasmiStore)
    (spare : List Word) (recursion maximum : Nat) : Result (ExportResult × WasmiStore) :=
  let linked := instantiate arena code.headers.size (trampoline instances wire outside)
  let lowered := code.appendFixture
  match prepareRun linked lowered ⟨arena.owner, arena.instances.size⟩ with
  | none => .fail .undef
  | some root =>
    let call := { root with ip := root.ip + 1 }
    invokeFromBlock lowered.words linked.lookup ⟨call, [], ⟨[], spare⟩, packStore store⟩
      (fixtureBlockCharge.toBitVec.truncate 32) recursion maximum

/-- The semantic result follows the admitted machine budget and the
same shared Host. Failure to charge the block settles the original store
with a pending native Wasmi OutOfFuel trap. -/
def expectedFixture {Env : Type} (arena : StoreArenas WasmiStore) (store : WasmiStore)
    (wire : Wire Env) (instances : Nat → WasmiInstance) : Result (ExportResult × WasmiStore) :=
  let initial := packStore store
  match consumeBlock initial.fuel (fixtureBlockCharge.toBitVec.truncate 32) with
  | none => settleStore store (.Err (.Wasm .OutOfFuel))
  | some fuel =>
    let caller := callerView instances ⟨{ initial with fuel }, some arena.instances.size⟩
    Aeneas.Std.bind (runShared caller wire) (fun (reply, final) =>
      Aeneas.Std.bind (pendingCall reply) (settleStore final.ctx.store))

/-- The checked instantiation derives the root frame, import handle,
typed trampoline, and saved successor. No caller supplies those
resolved handles or the outcome of the callback. -/
theorem fixture_executes {Env : Type} (arena : StoreArenas WasmiStore) (code : CodeMap) (store : WasmiStore)
    (wire : Wire Env) (instances : Nat → WasmiInstance) (outside : Callback WasmiStore)
    (spare : List Word) (recursion maximum : Nat)
    (callRoom : 0 < recursion) (valueRoom : 1 ≤ maximum)
    (enabled : meteringEnabled store) (idle : (budgetCell store.data).borrowCount = 0)
    (live : 0 < store.data.strong)
    (room : store.data.strong + NativeDispatchRc.Pinned.cloneStep < 2 ^ NativeDispatchRc.Pinned.pointerWidth) :
    invokeFixture arena code store wire instances outside spare recursion maximum =
      expectedFixture arena store wire instances := by
  let callback := trampoline instances wire outside
  let linked := instantiate arena code.headers.size callback
  let lowered := code.appendFixture
  let amount := fixtureBlockCharge.toBitVec.truncate 32
  obtain ⟨ready, instruction, bounded, resolved, entity, closure⟩ := fixture_ready arena code callback
  unfold invokeFixture expectedFixture
  change (match prepareRun linked lowered ⟨arena.owner, arena.instances.size⟩ with
    | none => Result.fail .undef
    | some root =>
      invokeFromBlock lowered.words linked.lookup
        ⟨{ root with ip := root.ip + 1 }, [], ⟨[], spare⟩, packStore store⟩ amount recursion maximum) = _
  rw [ready]
  let state : Active WasmiStore :=
    ⟨⟨code.words.size + 1, arena.instances.size⟩, [], ⟨[], spare⟩, packStore store⟩
  change invokeFromBlock lowered.words linked.lookup state amount recursion maximum = _
  change _ = (match consumeBlock state.store.fuel amount with
    | none => settleStore store (.Err (.Wasm .OutOfFuel))
    | some fuel =>
      let caller := callerView instances ⟨{ state.store with fuel }, some arena.instances.size⟩
      Aeneas.Std.bind (runShared caller wire) (fun (reply, final) =>
        Aeneas.Std.bind (pendingCall reply) (settleStore final.ctx.store)))
  cases charged : consumeBlock state.store.fuel amount with
  | none =>
    rw [rejected_block_settles _ _ _ _ _ _ charged]
    change settleStore (unpackStore (packStore store)) _ = _
    rw [WasmiCall.unpack_pack_store]
  | some fuel =>
    rw [admitted_block_calls _ _ _ _ _ _ _ charged]
    let admitted := { state with store := { state.store with fuel } }
    have enabledAfter : meteringEnabled (unpackStore admitted.store) := enabled
    obtain ⟨reply, final, _, ran, _, _, _, settled⟩ := linked_root_call_settles wire lowered.words linked.lookup
      admitted recursion maximum 0 arena.functions.size arena.trampolines.size instances outside
      instruction resolved entity closure bounded (Nat.ne_of_lt callRoom) valueRoom
      rfl rfl enabledAfter idle live room
    change invokeFromCall lowered.words linked.lookup admitted recursion maximum =
      Aeneas.Std.bind (runShared (callerView instances ⟨admitted.store, some admitted.frame.instanceId⟩) wire)
        (fun (reply, final) => Aeneas.Std.bind (pendingCall reply) (settleStore final.ctx.store))
    rw [settled, ran, bind_ok]

/-- Bind the composed executor to the exact Wasm consumed by the pinned
linker and CodeMap probe. -/
theorem exact_fixture_invocation :
    Artifact.Satisfies ArtifactBytes.bytes 30 (fun core =>
      WasmiAddress.fixtureShape core ∧
      ∀ {Env : Type} (arena : StoreArenas WasmiStore) (code : CodeMap) (store : WasmiStore)
        (wire : Wire Env) (instances : Nat → WasmiInstance) (outside : Callback WasmiStore)
        (spare : List Word) (recursion maximum : Nat),
        0 < recursion → 1 ≤ maximum → meteringEnabled store → (budgetCell store.data).borrowCount = 0 →
        0 < store.data.strong →
        store.data.strong + NativeDispatchRc.Pinned.cloneStep < 2 ^ NativeDispatchRc.Pinned.pointerWidth →
        invokeFixture arena code store wire instances outside spare recursion maximum =
          expectedFixture arena store wire instances) := by
  obtain ⟨loaded, shape⟩ := WasmiAddress.exact_fixture_shape
  exact ⟨loaded, shape, fixture_executes⟩

end NativeDispatchX2.FixtureInvocation

#audit_soroban_theorem NativeDispatchX2.FixtureInvocation.fixture_executes
#audit_soroban_artifact_theorem NativeDispatchX2.FixtureInvocation.exact_fixture_invocation for NativeDispatchX2.ArtifactBytes.bytes
