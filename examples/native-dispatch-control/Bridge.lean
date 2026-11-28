import NativeDispatchControl.Code.Funs
import SorobanLean.Host.ImportDispatch
import SorobanLean.ProofAudit

namespace NativeDispatchControl

open Aeneas.Std
open Code Code.vm.dispatch.ledger_proof
open SorobanLean

private def trapOf : Code.wasmi_core.trap.Trap → Wasm.Trap
  | .hostError kind code => .hostError kind code
  | .badSignature => .typeMismatch

private def lifted (step : Nat → Except Code.wasmi_core.trap.Trap α × Nat) :
    Host.ImportDispatch.Action Nat α :=
  ExceptT.mk fun state =>
    let (result, next) := step state
    (result.mapError trapOf, next)

/-- The caller projection of the untraced, protocol-admitted dispatcher.
    Shared host storage, budget writeback, and diagnostics are hook interfaces. -/
def hooks (host : Code.host.Host) (getter : Code.Getter) :
    Host.ImportDispatch.Hooks Nat Unit U64 U64 where
  checkProtocol := pure ()
  traceCall := fun _ => pure ()
  settleFuel := lifted host.settle
  chargeDispatch := lifted fun state => (host.charge, state)
  decodeArgs := fun _ => pure ()
  invoke := fun _ => host.invoke getter
  traceReturn := fun _ => pure ()
  augment := fun result state => (host.augment result, state)
  validateReturn := fun value => lifted fun state => (host.validate value, state)
  marshalReturn := fun value => lifted fun state =>
    ((host.marshal value).map fun
      | .inl word => .i32 word.bv
      | .inr word => .i64 word.bv, state)
  escalate := fun error state => (trapOf (host.escalate error), state)
  refillFuel := lifted host.refill

def observe (native : Result (core.result.Result I64 Trap × Caller)) :
    Result (Except Wasm.Trap (BitVec 64) × Nat) := do
  let (result, _, state) ← native
  let result := match result with
    | .Ok word => .ok word.bv
    | .Err trap => .error (trapOf trap)
  .ok (result, state)

private theorem decode_encode (result : Except E T) : leanResult (rustResult result) = result := by
  cases result <;> rfl

private theorem lifted_run (step : Nat → Except Code.wasmi_core.trap.Trap α × Nat) (state : Nat) :
    (lifted step).run state = (let (result, next) := step state; (result.mapError trapOf, next)) :=
  rfl

attribute [local simp] observe hooks lifted_run
  clone_dispatch_host settle_dispatch_fuel charge_dispatch_host
  invoke_get_ledger_version invoke_get_ledger_sequence invoke_get_max_live_until_ledger invoke_getter
  augment_dispatch_result decode_encode validate_dispatch_result marshal_dispatch_result
  escalate_dispatch_error refill_ledger_dispatch bad_dispatch_signature trapOf
  rustResult.eq_1 rustResult.eq_2 core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual core.convert.FromSame
  Except.map Except.mapError Except.bind

local macro "close_dispatch_case" : tactic => `(tactic| (simp_all <;> rfl))

local macro "solve_dispatch" root:ident host:ident state:ident getter:term : tactic => `(tactic|
  (rw [Host.ImportDispatch.run_nullary_untraced _ _ rfl rfl rfl (fun _ => rfl)]
   unfold $root
   rcases settled : Code.host.Host.settle $host $state with ⟨settlement, settledState⟩
   cases settlement with
   | error trap => close_dispatch_case
   | ok settledUnit =>
     cases settledUnit
     cases charged : Code.host.Host.charge $host with
     | error trap => close_dispatch_case
     | ok chargedUnit =>
       cases chargedUnit
       rcases invoked : Code.host.Host.invoke $host $getter settledState with ⟨result, invokedState⟩
       cases augmented : Code.host.Host.augment $host result with
       | error error =>
         rcases refill : Code.host.Host.refill $host invokedState with ⟨refilled, finalState⟩
         cases refilled <;> close_dispatch_case
       | ok value =>
         cases validated : Code.host.Host.validate $host value with
         | error trap => close_dispatch_case
         | ok checked =>
           cases marshaled : Code.host.Host.marshal $host checked with
           | error trap => close_dispatch_case
           | ok word =>
             rcases refill : Code.host.Host.refill $host invokedState with ⟨refilled, finalState⟩
             cases refilled <;> cases word <;> close_dispatch_case))

set_option maxHeartbeats 800000 in
theorem version (host : Code.host.Host) (state : Nat) :
    observe (get_ledger_version (host, state)) =
      .ok ((Host.ImportDispatch.run (hooks host .version) #[]).run state) := by
  solve_dispatch get_ledger_version host state (.version)

set_option maxHeartbeats 800000 in
theorem sequence (host : Code.host.Host) (state : Nat) :
    observe (get_ledger_sequence (host, state)) =
      .ok ((Host.ImportDispatch.run (hooks host .sequence) #[]).run state) := by
  solve_dispatch get_ledger_sequence host state (.sequence)

set_option maxHeartbeats 800000 in
theorem max_live_until (host : Code.host.Host) (state : Nat) :
    observe (get_max_live_until_ledger (host, state)) =
      .ok ((Host.ImportDispatch.run (hooks host .maxLiveUntil) #[]).run state) := by
  solve_dispatch get_max_live_until_ledger host state (.maxLiveUntil)

end NativeDispatchControl
