import SorobanLean.Host.FrameTtl

/-!
Decoded snapshot preparation and storage-frame execution.

Protocol 30 handles expiry in recording mode (storage.rs, handle_maybe_expired_entry).
Enforcing mode receives prepared entries. Here the caller supplies the finite list
of accesses to prepare, including any code and callee entries. The current instance
is read on entry. An instance map lives in its parent entry and has no separate TTL.
The snapshot includes archived persistent entries and coherent executable references.
Ledger minima for fresh writes must match the supplied minimum TTL. The model omits
recording trace discovery, XDR, rent, budget, classic entries and archive I/O.
-/
namespace SorobanLean.Host.RestoredFrame

open LedgerState

structure PreparedEntry (α : Type) where
  entry : Option (Storage.Entry α)
  restored : Bool

/-- Only archived persistent entries incur a checked restoration deadline. -/
def prepareEntry {α : Type} (sequence minPersistentTtl : UInt32) (dur : Storage.Durability)
    (entry : Option (Storage.Entry α)) : Except HostError (PreparedEntry α) :=
  match dur, entry with
  | .instance, _ | _, none => .ok ⟨entry, false⟩
  | _, some ⟨_, none⟩ => .error (.hostError 3 7)
  | _, some ⟨value, some deadline⟩ =>
    if deadline < sequence then
      if dur = .temporary then .ok ⟨none, false⟩
      else match LedgerContext.checkedLiveUntilLedger sequence.toBitVec minPersistentTtl.toBitVec with
        | none => .error (.hostError 3 7)
        | some live => .ok ⟨some ⟨value, some ⟨live⟩⟩, true⟩
    else .ok ⟨entry, false⟩

theorem temporary_expired {α : Type} (v : α) (seq ttl old : UInt32) (expired : old < seq) :
    prepareEntry seq ttl .temporary (some ⟨v, some old⟩) = .ok ⟨none, false⟩ := by
  simp [prepareEntry, expired]

theorem persistent_restored {α : Type} (v : α) (seq ttl old live : UInt32)
    (expired : old < seq) (fits : live.toNat = seq.toNat + (ttl.toNat - 1)) :
    prepareEntry seq ttl .persistent (some ⟨v, some old⟩) =
      .ok ⟨some ⟨v, some live⟩, true⟩ := by
  have deadline := (LedgerContext.checked_live_until_ledger_ok_iff
    seq.toBitVec ttl.toBitVec live.toBitVec).mpr fits
  simp [prepareEntry, expired, deadline]

theorem live_unchanged {α : Type} (v : α) (seq ttl old : UInt32) (dur : Storage.Durability)
    (live : ¬ old < seq) :
    prepareEntry seq ttl dur (some ⟨v, some old⟩) = .ok ⟨some ⟨v, some old⟩, false⟩ := by
  cases dur <;> simp [prepareEntry, live]

/-- Every persistent restore is live immediately, including a zero minimum TTL. -/
theorem restored_live {α : Type} {v : α} {seq ttl old live : UInt32}
    (ok : prepareEntry seq ttl .persistent (some ⟨v, some old⟩) =
      .ok ⟨some ⟨v, some live⟩, true⟩) : seq.toNat ≤ live.toNat := by
  by_cases expired : old < seq
  · cases h : LedgerContext.checkedLiveUntilLedger seq.toBitVec ttl.toBitVec with
    | none => simp [prepareEntry, expired, h] at ok
    | some deadline =>
      simp [prepareEntry, expired, h] at ok
      cases ok
      change seq.toBitVec.toNat ≤ deadline.toNat
      rw [(LedgerContext.checked_live_until_ledger_ok_iff _ _ _).mp h]
      exact Nat.le_add_right _ _
  · simp [prepareEntry, expired] at ok

abbrev DataSlot := Storage.Slot Auth.ContractId RuntimeVal

inductive Key where
  | data (slot : DataSlot)
  | contract (key : ContractTtl.Key)
  deriving DecidableEq

abbrev Access := Key × Storage.Access

/-- Contract-owned executable tags are one persistent key in both projections. -/
def contractKey : ContractTtl.Key → Key
  | .reference r => match slotOfRef r with
    | some slot => .data slot
    | none => .contract (.reference r)
  | k => .contract k

def dataKey (slot : DataSlot) : Key :=
  if slot.durability = .instance then .contract (.instance slot.contract) else .data slot

structure Snapshot where
  state : State
  footprint : Key → Option Storage.Access := fun _ => none
  restored : List Key := []

def record (before : Snapshot) (state : State) (key : Key) (requested : Storage.Access)
    (restored : Bool) : Snapshot :=
  let access := if restored || before.footprint key == some .readWrite then .readWrite else requested
  { state
    footprint := fun k => if k = key then some access else before.footprint k
    restored := if restored then key :: before.restored else before.restored }

theorem restore_promotes (before : Snapshot) (state : State) (key : Key) (a : Storage.Access) :
    (record before state key a true).footprint key = some .readWrite := by simp [record]

theorem write_retained (before : Snapshot) (state : State) (key : Key) (a : Storage.Access)
    (previous : before.footprint key = some .readWrite) :
    (record before state key a false).footprint key = some .readWrite := by simp [record, previous]

def prepareAccess (seq ttl : UInt32) (snap : Snapshot) (access : Access) :
    Except HostError Snapshot := do
  let key := match access.1 with
    | .data slot => dataKey slot
    | .contract k => contractKey k
  let s := snap.state
  match key with
  | .data slot =>
    let prepared ← prepareEntry seq ttl slot.durability (s.store slot)
    let store := Storage.updateSlot s.store slot prepared.entry
    return record snap {s with store} key access.2 prepared.restored
  | .contract k =>
    let slot := ContractTtl.slot k
    let prepared ← prepareEntry seq ttl .persistent (s.contractTtl slot)
    let contractTtl := Storage.updateSlot s.contractTtl slot prepared.entry
    return record snap {s with contractTtl} key access.2 prepared.restored

/-- Materialize precisely the recorded footprint, including the nonce view. -/
def Snapshot.context (snap : Snapshot) (ctx : Context) : Context :=
  let footprint := fun slot => snap.footprint (dataKey slot)
  { ctx with
    storage := {ctx.storage with footprint}
    ttlContext := {ctx.ttlContext with footprint := fun slot => snap.footprint (contractKey slot.key)}
    signedAuthorization := ctx.signedAuthorization.map fun sa =>
      {sa with nonceContext := {sa.nonceContext with footprint := fun slot => footprint (nonceSlot slot.key)}} }

def prepare (ctx : Context) (s : State) (ttl : UInt32) (accesses : List Access) :
    Except HostError Snapshot := do
  let initial : Snapshot := { state := {s with store := projectStorage s.contractTtl s.store} }
  let current : Access := (.contract (.instance ctx.contractId), .readOnly)
  let snap ← (current :: accesses).foldlM (prepareAccess ctx.time.sequence ttl) initial
  let state := snap.state
  match state.contractTtl (ContractTtl.slot (.instance ctx.contractId)) with
  | some ⟨.instance _, _⟩ =>
    return {snap with state := {state with contractTtl := projectReferences state.store state.contractTtl}}
  | none => throw (.hostError 3 3)
  | _ => throw (.hostError 3 7)

/-- The savepoint precedes restoration. A failure during preparation never
enters the body. A failed body leaves its events marked as unsuccessful. -/
def runTx (ctx : Context) (s : State) (ttl : UInt32) (accesses : List Access)
    (body : StorageFrame.Action RuntimeVal) : Except HostError RuntimeVal × State :=
  match prepare ctx s ttl accesses with
  | .error e => (.error e, s)
  | .ok snap =>
    let frame := StorageFrame.finish (snap.context ctx) body
    LedgerState.runTx (fun _ => frame.run snap.state) s

theorem rejected {ctx s ttl accesses e} (body : StorageFrame.Action RuntimeVal)
    (failed : prepare ctx s ttl accesses = .error e) :
    runTx ctx s ttl accesses body = (.error e, s) := by simp [runTx, failed]

theorem commit {ctx s ttl accesses body snap value t}
    (ready : prepare ctx s ttl accesses = .ok snap)
    (ok : (StorageFrame.finish (snap.context ctx) body).run snap.state = (.ok value, t)) :
    runTx ctx s ttl accesses body = (.ok value, t) := by
  simp [runTx, ready, LedgerState.runTx, ExceptT.run, ok]

theorem rollback {ctx s ttl accesses body snap e t}
    (ready : prepare ctx s ttl accesses = .ok snap)
    (failed : (StorageFrame.finish (snap.context ctx) body).run snap.state = (.error e, t)) :
    runTx ctx s ttl accesses body = (.error e, rollbackChild s t) := by
  simp [runTx, ready, LedgerState.runTx, ExceptT.run, failed]

/-- A rejected transaction cannot leak a new deadline or an expired-slot
deletion, irrespective of how much of the access list was prepared. -/
theorem failed_preserves_ledger {ctx s ttl accesses body e t}
    (failed : runTx ctx s ttl accesses body = (.error e, t)) :
    t.store = s.store ∧ t.contractTtl = s.contractTtl := by
  cases h : prepare ctx s ttl accesses with
  | error =>
    rw [rejected body h] at failed
    cases failed
    exact ⟨rfl, rfl⟩
  | ok snap =>
    cases hframe : (StorageFrame.finish (snap.context ctx) body).run snap.state with
    | mk result u =>
      cases result with
      | error =>
        rw [rollback h hframe] at failed
        cases failed
        exact ⟨rfl, rfl⟩
      | ok =>
        rw [commit h hframe] at failed
        cases failed

end SorobanLean.Host.RestoredFrame
#assert_module_standard_axioms
