import NativeFrameRollback
import SorobanLean.ProofAudit

namespace NativeAuthRollback

structure Tracker (Pattern Match : Type) where
  pattern : Pattern
  exhausted : Bool
  verified : Bool
  matchStack : List Match
  rootExhaustedFrame : Option Nat
  fullyProcessed : Bool

structure Snapshot where
  exhausted : Bool
  subInvocationCount : Nat
  verified : Bool

structure Manager (Pattern Match CallFrame : Type) where
  callStack : List CallFrame
  tracker : Tracker Pattern Match
  canBorrowMut : Bool

inductive Failure where
  | snapshotLength
  | trackerBusy
  | snapshotShape
  deriving DecidableEq

/-- A successful read captures the two mutable leaf fields. A tracker under
exclusive authentication yields `none` at the same vector index. -/
def capture (tracker : Tracker Pattern Match) (canBorrow : Bool) : List (Option Snapshot) :=
  [if canBorrow then some ⟨tracker.exhausted, 0, tracker.verified⟩ else none]

theorem capture_snapshot_index (tracker : Tracker Pattern Match) (canBorrow : Bool) :
    (capture tracker canBorrow)[0]? =
      some (if canBorrow then some ⟨tracker.exhausted, 0, tracker.verified⟩ else none) := rfl

/-- A leaf node writes its exhaustion bit before the child-count check. A
successful rollback clears the root markers when the saved root is unexhausted,
then restores the account tracker's verification bit. -/
def rollbackLeaf (snapshot : Snapshot) (tracker : Tracker Pattern Match) :
    Except Failure Unit × Tracker Pattern Match :=
  let restored := {tracker with exhausted := snapshot.exhausted}
  if snapshot.subInvocationCount ≠ 0 then (.error .snapshotShape, restored)
  else
    let ready := if snapshot.exhausted then restored else
      {restored with rootExhaustedFrame := none, fullyProcessed := false}
    (.ok (), {ready with verified := snapshot.verified})

def rollbackSingleton (snapshots : List (Option Snapshot)) (manager : Manager Pattern Match CallFrame) :
    Except Failure Unit × Manager Pattern Match CallFrame :=
  match snapshots with
  | [none] => (.ok (), manager)
  | [some snapshot] =>
    if manager.canBorrowMut then
      let (status, tracker) := rollbackLeaf snapshot manager.tracker
      (status, {manager with tracker})
    else (.error .trackerBusy, manager)
  | _ => (.error .snapshotLength, manager)

private def popTracker (tracker : Tracker Pattern Match) : Tracker Pattern Match :=
  let matchStack := tracker.matchStack.tail
  let fullyProcessed := match tracker.rootExhaustedFrame with
    | none => tracker.fullyProcessed
    | some frame => if frame ≥ matchStack.length then true else tracker.fullyProcessed
  {tracker with matchStack, fullyProcessed}

/-- The enforcing authorization manager has one account tracker and an empty
invoker-contract tracker list. The account tracker has non-delegated credentials
and a leaf invocation. Both stacks are stored innermost first. -/
def popFrame (snapshots : Option (List (Option Snapshot))) (manager : Manager Pattern Match CallFrame) :
    Except Failure Unit × Manager Pattern Match CallFrame :=
  let entry : Except Failure Unit × Manager Pattern Match CallFrame := match snapshots with
    | none => (.ok (), manager)
    | some saved => rollbackSingleton saved manager
  let (status, restored) := entry
  match status with
  | .error error => (.error error, restored)
  | .ok () =>
    match restored.callStack with
    | [] => (.ok (), restored)
    | _ :: callStack =>
      let tracker := if restored.canBorrowMut then popTracker restored.tracker else restored.tracker
      (.ok (), {restored with callStack, tracker})

theorem wrong_count_preserves_manager (snapshots : List (Option Snapshot))
    (manager : Manager Pattern Match CallFrame) (different : snapshots.length ≠ 1) :
    popFrame (some snapshots) manager = (.error .snapshotLength, manager) := by
  cases snapshots with
  | nil => rfl
  | cons head tail =>
    cases tail with
    | nil => exact False.elim (different rfl)
    | cons _ _ => cases head <;> rfl

theorem absent_snapshot_skips_busy_tracker (manager : Manager Pattern Match CallFrame)
    (frame : CallFrame) (rest : List CallFrame) (stack : manager.callStack = frame :: rest)
    (busy : manager.canBorrowMut = false) :
    popFrame (some [none]) manager = (.ok (), {manager with callStack := rest}) := by
  simp [popFrame, rollbackSingleton, busy, stack]

theorem present_snapshot_requires_mutable_borrow (manager : Manager Pattern Match CallFrame)
    (snapshot : Snapshot) (busy : manager.canBorrowMut = false) :
    popFrame (some [some snapshot]) manager = (.error .trackerBusy, manager) := by
  simp [popFrame, rollbackSingleton, busy]

theorem bad_leaf_writes_exhaustion_before_error (manager : Manager Pattern Match CallFrame)
    (snapshot : Snapshot) (ready : manager.canBorrowMut = true)
    (badShape : snapshot.subInvocationCount ≠ 0) :
    popFrame (some [some snapshot]) manager =
      (.error .snapshotShape, {manager with tracker := {manager.tracker with exhausted := snapshot.exhausted}}) := by
  simp [popFrame, rollbackSingleton, rollbackLeaf, ready, badShape]

theorem unexhausted_leaf_restored_and_popped (manager : Manager Pattern Match CallFrame)
    (verified : Bool) (frame : CallFrame) (rest : List CallFrame)
    (stack : manager.callStack = frame :: rest) (ready : manager.canBorrowMut = true) :
    popFrame (some [some ⟨false, 0, verified⟩]) manager =
      (.ok (), {manager with callStack := rest, tracker := {manager.tracker with
        exhausted := false, verified, matchStack := manager.tracker.matchStack.tail,
        rootExhaustedFrame := none, fullyProcessed := false} }) := by
  simp [popFrame, rollbackSingleton, rollbackLeaf, popTracker, ready, stack]

abbrev FrameState (StorageMap Footprint Event Pattern Match CallFrame Frame : Type) :=
  NativeFrameRollback.State StorageMap Footprint Event (Manager Pattern Match CallFrame) Frame

/-- Supplies the authorization part of frame cleanup. The enclosing context
check, linear-memory refund, and final depth check are assumed to succeed. -/
def frameCleanup (encode : Failure → HostError) :
    NativeFrameRollback.Cleanup StorageMap Footprint Event (Manager Pattern Match CallFrame) Frame
      (List (Option Snapshot)) HostError :=
  fun _ snapshots state =>
    let (status, authorization) := popFrame snapshots state.authorization
    (status.mapError encode, {state with authorization})

theorem failed_frame_restores_leaf (original : HostError) (encode : Failure → HostError)
    (before : FrameState StorageMap Footprint Event Pattern Match CallFrame Frame)
    (dirty : FrameState StorageMap Footprint Event Pattern Match CallFrame Frame)
    (frame : CallFrame) (rest : List CallFrame)
    (stack : dirty.authorization.callStack = frame :: rest) (ready : dirty.authorization.canBorrowMut = true)
    (unexhausted : before.authorization.tracker.exhausted = false) :
    let savepoint := NativeFrameRollback.capture before (capture before.authorization.tracker true)
    let restored := (NativeFrameRollback.restore savepoint dirty).2
    NativeFrameRollback.returnedError original savepoint dirty (frameCleanup encode) =
      (original, {restored with authorization := {
        dirty.authorization with callStack := rest, tracker := {dirty.authorization.tracker with
          exhausted := false, verified := before.authorization.tracker.verified,
          matchStack := dirty.authorization.tracker.matchStack.tail,
          rootExhaustedFrame := none, fullyProcessed := false} } }) := by
  simp [NativeFrameRollback.returnedError, NativeFrameRollback.capture, NativeFrameRollback.restore,
    capture, unexhausted, frameCleanup, Except.mapError,
    unexhausted_leaf_restored_and_popped _ before.authorization.tracker.verified frame rest stack ready]

end NativeAuthRollback

#audit_soroban_theorem NativeAuthRollback.capture_snapshot_index
#audit_soroban_theorem NativeAuthRollback.wrong_count_preserves_manager
#audit_soroban_theorem NativeAuthRollback.absent_snapshot_skips_busy_tracker
#audit_soroban_theorem NativeAuthRollback.present_snapshot_requires_mutable_borrow
#audit_soroban_theorem NativeAuthRollback.bad_leaf_writes_exhaustion_before_error
#audit_soroban_theorem NativeAuthRollback.unexhausted_leaf_restored_and_popped
#audit_soroban_theorem NativeAuthRollback.failed_frame_restores_leaf
