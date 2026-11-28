import NativeInvokeFrameEntry
import NativeInvokePublication.FramePublication

namespace NativeInvokeFrameEntry.Publication

open Aeneas.Std
open NativeFrameRollback (State Savepoint Cleanup returnedError)
open NativeInvokePublication (Outcome Payload Status)
open NativeInvokePublication.FramePublication (rejectAndPublish)

/-- The publication projection uses the opaque return-value identity only
on the success path. The error carries the exact Host error word. -/
def publishReturned (returned : Except U64 ScVal × FrameState) (identity : ScVal → U64)
    (traced : Bool) (clearTrace : Status) (finish : FrameState → Status)
    (encoded ledger events : Payload) : Result (Outcome × FrameState) :=
  let invoked := match returned.1 with
    | .ok value => core.result.Result.Ok (identity value)
    | .error error => core.result.Result.Err error
  Aeneas.Std.bind
    (NativeInvokePublication.Code.publish traced clearTrace (finish returned.2) invoked encoded ledger events)
    (fun published => .ok (published, returned.2))

/-- A direct Wasm frame error travels through the returned Host result to
the same publication boundary as the outer frame's rollback receipt. -/
theorem direct_wasm_error_routes_to_publication [DecidableEq ContractId]
    (decode : Decode InputName InputArg Symbol Value U64)
    (address : Address ContractId) (inputName : InputName) (args : List InputArg) (frames : List (Option ContractId))
    (ops : WasmOps ContractId Vm Instance Hash U64)
    (inner : WithWasmFrame Vm Instance Symbol Value Object U64)
    (raw : Vm → Symbol → List Value → Bool → Except U64 Value)
    (encode : Value → Except U64 ScVal) (call : Call ContractId Symbol Value)
    (entry : WasmEntry Vm Instance Symbol Value Object) (error : U64)
    (savepoint : Savepoint StorageMap AuthSnapshot)
    (dirty : State StorageMap Footprint Event Auth Frame)
    (cleanup : Cleanup StorageMap Footprint Event Auth Frame AuthSnapshot U64)
    (success : Value → Except U64 Value × State StorageMap Footprint Event Auth Frame)
    (identity : ScVal → U64) (traced : Bool) (clearTrace : Status)
    (finish : State StorageMap Footprint Event Auth Frame → Status)
    (encoded ledger events : Payload)
    (admitted : externalCall decode address inputName args frames = .ok call)
    (prepared : prepareWasm ops call = .ok entry)
    (rejected : inner entry (fun () => raw entry.vm entry.name entry.args false) = .error error) :
    publishReturned
      (invokeWasmContract decode address inputName args frames ops (finishOuterFrame savepoint dirty cleanup success)
        inner raw encode) identity traced clearTrace finish encoded ledger events =
      rejectAndPublish error savepoint dirty cleanup traced clearTrace finish encoded ledger events := by
  rw [wasm_error_routes_to_outer_rollback decode address inputName args frames ops inner raw encode call entry
    error savepoint dirty cleanup success admitted prepared rejected]
  unfold publishReturned rejectAndPublish
  cases returnedError error savepoint dirty cleanup
  rfl

/-- After the admitted Wasm frame and Host return conversion succeed, the
extractor's publication tail returns the encoded value and both output vectors. -/
theorem direct_wasm_success_is_published [DecidableEq ContractId]
    (decode : Decode InputName InputArg Symbol Value U64)
    (address : Address ContractId) (inputName : InputName) (args : List InputArg)
    (frames : List (Option ContractId)) (ops : WasmOps ContractId Vm Instance Hash U64)
    (outer : WithHostFrame Value U64 FrameState)
    (inner : WithWasmFrame Vm Instance Symbol Value Object U64)
    (raw : Vm → Symbol → List Value → Bool → Except U64 Value)
    (encode : Value → Except U64 ScVal) (call : Call ContractId Symbol Value)
    (entry : WasmEntry Vm Instance Symbol Value Object)
    (value : Value) (scVal : ScVal) (final : FrameState)
    (identity : ScVal → U64) (clearTrace : Status) (finish : FrameState → Status)
    (encoded ledger events : U64)
    (admitted : externalCall decode address inputName args frames = .ok call)
    (prepared : prepareWasm ops call = .ok entry)
    (completed : outer .invokeContract
      (fun () => inner entry (fun () => raw entry.vm entry.name entry.args false)) = (.ok value, final))
    (converted : encode value = .ok scVal) (finished : finish final = .Ok ()) :
    publishReturned (invokeWasmContract decode address inputName args frames ops outer inner raw encode)
      identity false clearTrace finish (.Ok encoded) (.Ok ledger) (.Ok events) =
      .ok (.Ok (.Ok encoded, some ledger, some events), final) := by
  have returned : invokeWasmContract decode address inputName args frames ops outer inner raw encode =
      (.ok scVal, final) := by
    rw [admitted_invoke_routes_raw decode address inputName args frames ops outer inner raw encode call entry
      admitted prepared]
    simp only [invokeFunction, completed, Bind.bind, Except.bind, converted]
  rw [returned, publishReturned]
  change Aeneas.Std.bind (NativeInvokePublication.Code.publish false clearTrace (finish final)
    (.Ok (identity scVal)) (.Ok encoded) (.Ok ledger) (.Ok events)) _ = _
  rw [finished, NativeInvokePublication.completed_success_publishes, bind_ok]

end NativeInvokeFrameEntry.Publication

#audit_soroban_theorem NativeInvokeFrameEntry.Publication.direct_wasm_error_routes_to_publication
#audit_soroban_theorem NativeInvokeFrameEntry.Publication.direct_wasm_success_is_published
