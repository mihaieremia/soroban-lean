import NativeFrameRollback
import NativeInvokePublication.Bridge

namespace NativeInvokePublication.FramePublication

open Aeneas.Std
open NativeFrameRollback (State Savepoint Cleanup capture restore returnedError)

/-- Pass the frame cleanup result to the extracted embedder publication branch.
Trace removal and Host finalization are supplied for the resulting state. -/
def rejectAndPublish (error : U64) (savepoint : Savepoint StorageMap AuthSnapshot)
    (dirty : State StorageMap Footprint Event Auth Frame)
    (cleanup : Cleanup StorageMap Footprint Event Auth Frame AuthSnapshot U64)
    (traced : Bool) (clearTrace : Status) (finish : State StorageMap Footprint Event Auth Frame → Status)
    (encoded ledger events : Payload) : Result (Outcome × State StorageMap Footprint Event Auth Frame) :=
  let (rejected, final) := returnedError error savepoint dirty cleanup
  Aeneas.Std.bind (Code.publish traced clearTrace (finish final) (.Err rejected) encoded ledger events)
    (fun published => .ok (published, final))

theorem rejection_publication_matches (error : U64) (savepoint : Savepoint StorageMap AuthSnapshot)
    (dirty : State StorageMap Footprint Event Auth Frame)
    (cleanup : Cleanup StorageMap Footprint Event Auth Frame AuthSnapshot U64)
    (traced : Bool) (clearTrace : Status) (finish : State StorageMap Footprint Event Auth Frame → Status)
    (encoded ledger events : Payload) :
    let (rejected, final) := returnedError error savepoint dirty cleanup
    let published : Outcome := match (if traced then clearTrace else .Ok ()) with
      | .Err traceError => .Err traceError
      | .Ok _ => match finish final with
        | .Err finishError => .Err finishError
        | .Ok _ => .Ok (.Err rejected, none, none)
    rejectAndPublish error savepoint dirty cleanup traced clearTrace finish encoded ledger events =
      .ok (published, final) := by
  unfold rejectAndPublish
  cases returnedError error savepoint dirty cleanup with
  | mk rejected final =>
    simp only [publication_matches, bind_ok]
    cases traced <;> cases clearTrace <;> cases finish final <;> rfl

/-- Storage and event rollback happen before authorization cleanup. A successful
cleanup and finalization return the original error with empty public output. -/
theorem restored_frame_rejects_without_publication (error : U64)
    (before : State StorageMap Footprint Event Auth Frame)
    (frame : Frame) (rest : List Frame) (dirtyStorage : StorageMap) (newFootprint : Footprint)
    (suffix : List (NativeFrameRollback.BufferedEvent Event)) (dirtyAuth : Auth) (authSnapshot : AuthSnapshot)
    (final : State StorageMap Footprint Event Auth Frame)
    (cleanup : Cleanup StorageMap Footprint Event Auth Frame AuthSnapshot U64)
    (finish : State StorageMap Footprint Event Auth Frame → Status)
    (cleaned : cleanup (some frame) (some authSnapshot)
      ⟨rest, before.storageMap, newFootprint,
        before.events ++ suffix.map (fun (payload, _) => (payload, .failedCall)), dirtyAuth⟩ = (.ok (), final))
    (finished : finish final = .Ok ()) (traced : Bool) (encoded ledger events : Payload) :
    rejectAndPublish error (capture before authSnapshot)
      ⟨frame :: rest, dirtyStorage, newFootprint, before.events ++ suffix, dirtyAuth⟩
      cleanup traced (.Ok ()) finish encoded ledger events =
      .ok (.Ok (.Err error, none, none), final) := by
  let checkpoint := capture before authSnapshot
  let dirty : State StorageMap Footprint Event Auth Frame :=
    ⟨frame :: rest, dirtyStorage, newFootprint, before.events ++ suffix, dirtyAuth⟩
  have restored := NativeFrameRollback.restored_snapshot before frame rest dirtyStorage newFootprint suffix
    dirtyAuth authSnapshot
  have rejected : returnedError error checkpoint dirty cleanup = (error, final) := by
    apply NativeFrameRollback.returned_error_routed
    change cleanup (restore checkpoint dirty).1 (some authSnapshot) (restore checkpoint dirty).2 = _
    rw [show restore checkpoint dirty = _ from restored]
    exact cleaned
  have receipt := rejection_publication_matches error checkpoint dirty cleanup traced (.Ok ()) finish
    encoded ledger events
  rw [rejected] at receipt
  simpa only [finished, ite_self] using receipt

end NativeInvokePublication.FramePublication

#audit_soroban_theorem NativeInvokePublication.FramePublication.rejection_publication_matches
#audit_soroban_theorem NativeInvokePublication.FramePublication.restored_frame_rejects_without_publication
