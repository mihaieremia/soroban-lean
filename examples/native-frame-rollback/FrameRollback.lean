import SorobanLean.ProofAudit

namespace NativeFrameRollback

inductive EventStatus where
  | failedCall
  | successfulCall
  deriving DecidableEq

abbrev BufferedEvent (Event : Type) := Event × EventStatus

/-- The native event buffer retains payloads and only changes the suffix's status. -/
def markFailedFrom (cut : Nat) (events : List (BufferedEvent Event)) :
    List (BufferedEvent Event) :=
  events.take cut ++ (events.drop cut).map (fun (payload, _) => (payload, .failedCall))

theorem event_suffix_marked (prior failed : List (BufferedEvent Event)) :
    markFailedFrom prior.length (prior ++ failed) =
      prior ++ failed.map (fun (payload, _) => (payload, .failedCall)) := by
  simp [markFailedFrom]

theorem event_payloads_preserved (cut : Nat) (events : List (BufferedEvent Event)) :
    (markFailedFrom cut events).map Prod.fst = events.map Prod.fst := by
  unfold markFailedFrom
  rw [List.map_append, List.map_map]
  change (events.take cut).map Prod.fst ++ (events.drop cut).map Prod.fst = _
  rw [← List.map_append, List.take_append_drop]

structure Savepoint (StorageMap AuthSnapshot : Type) where
  storageMap : StorageMap
  eventCut : Nat
  authorization : AuthSnapshot

/-- The frame stack has the current frame at its head. The footprint lives
outside the durable storage map snapshot. -/
structure State (StorageMap Footprint Event Auth Frame : Type) where
  frames : List Frame
  storageMap : StorageMap
  footprint : Footprint
  events : List (BufferedEvent Event)
  authorization : Auth

def capture (state : State StorageMap Footprint Event Auth Frame)
    (authorization : AuthSnapshot) : Savepoint StorageMap AuthSnapshot :=
  ⟨state.storageMap, state.events.length, authorization⟩

/-- From the popped context through the storage and event mutations. This
projection starts after the necessary context, storage and event borrows succeed. -/
def restore (savepoint : Savepoint StorageMap AuthSnapshot)
    (state : State StorageMap Footprint Event Auth Frame) :
    Option Frame × State StorageMap Footprint Event Auth Frame :=
  (state.frames.head?, { state with
    frames := state.frames.tail
    storageMap := savepoint.storageMap
    events := markFailedFrom savepoint.eventCut state.events })

theorem restored_snapshot (before : State StorageMap Footprint Event Auth Frame)
    (frame : Frame) (rest : List Frame) (dirtyStorage : StorageMap) (footprint : Footprint)
    (events : List (BufferedEvent Event)) (dirtyAuth : Auth) (authSnapshot : AuthSnapshot) :
    restore (capture before authSnapshot)
      ⟨frame :: rest, dirtyStorage, footprint, before.events ++ events, dirtyAuth⟩ =
      (some frame, ⟨rest, before.storageMap, footprint,
        before.events ++ events.map (fun (payload, _) => (payload, .failedCall)), dirtyAuth⟩) := by
  simp [restore, capture, event_suffix_marked]

abbrev Cleanup (StorageMap Footprint Event Auth Frame AuthSnapshot HostError : Type) :=
  Option Frame → Option AuthSnapshot → State StorageMap Footprint Event Auth Frame →
    Except HostError Unit × State StorageMap Footprint Event Auth Frame

/-- The returned-error arm after lifecycle hooks. `cleanup` starts with
authorization rollback and includes the remaining frame-pop checks and refund. -/
def returnedError (error : HostError) (savepoint : Savepoint StorageMap AuthSnapshot)
    (state : State StorageMap Footprint Event Auth Frame)
    (cleanup : Cleanup StorageMap Footprint Event Auth Frame AuthSnapshot HostError) :
    HostError × State StorageMap Footprint Event Auth Frame :=
  let (frame, restored) := restore savepoint state
  let (status, final) := cleanup frame (some savepoint.authorization) restored
  let error := match status with
    | .ok () => error
    | .error later => later
  (error, final)

theorem returned_error_routed (error : HostError) (savepoint : Savepoint StorageMap AuthSnapshot)
    (state final : State StorageMap Footprint Event Auth Frame)
    (cleanup : Cleanup StorageMap Footprint Event Auth Frame AuthSnapshot HostError)
    (cleaned : cleanup (restore savepoint state).1 (some savepoint.authorization) (restore savepoint state).2 =
      (.ok (), final)) :
    returnedError error savepoint state cleanup = (error, final) := by
  simp [returnedError, cleaned]

theorem cleanup_error_precedes (error later : HostError) (savepoint : Savepoint StorageMap AuthSnapshot)
    (state final : State StorageMap Footprint Event Auth Frame)
    (cleanup : Cleanup StorageMap Footprint Event Auth Frame AuthSnapshot HostError)
    (cleaned : cleanup (restore savepoint state).1 (some savepoint.authorization) (restore savepoint state).2 =
      (.error later, final)) :
    returnedError error savepoint state cleanup = (later, final) := by
  simp [returnedError, cleaned]

end NativeFrameRollback

#audit_soroban_theorem NativeFrameRollback.event_suffix_marked
#audit_soroban_theorem NativeFrameRollback.event_payloads_preserved
#audit_soroban_theorem NativeFrameRollback.restored_snapshot
#audit_soroban_theorem NativeFrameRollback.returned_error_routed
#audit_soroban_theorem NativeFrameRollback.cleanup_error_precedes
