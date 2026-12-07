import SorobanLean.Host.RuntimeVal

namespace SorobanLean.Host.Events

structure ContractEvent where
  contractId : BitVec 256
  topics : List RuntimeVal
  data : RuntimeVal
  isSystem : Bool := false
  inSuccessfulCall : Bool := true
  deriving DecidableEq, Repr

abbrev Buffer := Array ContractEvent

def record (buffer : Buffer) (contractId : BitVec 256)
    (topics : List RuntimeVal) (data : RuntimeVal) : Buffer :=
  buffer.push { contractId, topics, data }

def recordSystem (buffer : Buffer) (contractId : BitVec 256)
    (topics : List RuntimeVal) (data : RuntimeVal) : Buffer :=
  buffer.push ⟨contractId, topics, data, true, true⟩

/-- Mark events from index `mark` onward as emitted inside a failed call (`FromFailedCall`). -/
def Buffer.rollback (buffer : Buffer) (mark : Nat) : Buffer :=
  ⟨buffer.toList.zipIdx.map fun (ev, idx) =>
    if idx < mark then ev else { ev with inSuccessfulCall := false }⟩

/-- Committed non-diagnostic contract events (`inSuccessfulCall && !isSystem`). -/
def Buffer.contractEvents (buffer : Buffer) : List ContractEvent :=
  buffer.toList.filter fun ev => ev.inSuccessfulCall && !ev.isSystem

theorem record_order (buffer : Buffer) (contractId : BitVec 256)
    (topics : List RuntimeVal) (data : RuntimeVal) :
    (record buffer contractId topics data).toList =
      buffer.toList ++ [⟨contractId, topics, data, false, true⟩] := by
  simp [record]

theorem recordSystem_order (buffer : Buffer) (contractId : BitVec 256)
    (topics : List RuntimeVal) (data : RuntimeVal) :
    (recordSystem buffer contractId topics data).toList =
      buffer.toList ++ [⟨contractId, topics, data, true, true⟩] := by
  simp [recordSystem]

private theorem map_zipIdx_lt (xs : List ContractEvent) (offset mark : Nat)
    (h : offset + xs.length ≤ mark) :
    (xs.zipIdx offset).map (fun (ev, idx) =>
      if idx < mark then ev else { ev with inSuccessfulCall := false }) = xs := by
  induction xs generalizing offset with
  | nil => rfl
  | cons x rest ih =>
    have hlt : offset < mark := by simp at h; omega
    have hrest : (offset + 1) + rest.length ≤ mark := by simp at h; omega
    simp [List.zipIdx, hlt, ih (offset + 1) hrest]

private theorem map_zipIdx_ge (xs : List ContractEvent) (offset mark : Nat)
    (h : mark ≤ offset) :
    (xs.zipIdx offset).map (fun (ev, idx) =>
      if idx < mark then ev else { ev with inSuccessfulCall := false }) =
      xs.map (fun ev => { ev with inSuccessfulCall := false }) := by
  induction xs generalizing offset with
  | nil => rfl
  | cons x rest ih =>
    have hge : ¬ offset < mark := Nat.not_lt.mpr h
    have hrest : mark ≤ offset + 1 := by omega
    simp [List.zipIdx, hge, ih (offset + 1) hrest]

theorem Buffer.rollback_size (buffer : Buffer) (mark : Nat) :
    (Buffer.rollback buffer mark).size = buffer.size := by
  simp [Buffer.rollback]

theorem Buffer.rollback_append (prior child : List ContractEvent) :
    (Buffer.rollback ⟨prior ++ child⟩ prior.length).toList =
      prior ++ child.map (fun ev => { ev with inSuccessfulCall := false }) := by
  simp only [Buffer.rollback, List.zipIdx_append, List.map_append, Nat.zero_add]
  change (prior.zipIdx 0).map _ ++ (child.zipIdx prior.length).map _ = _
  rw [map_zipIdx_lt prior 0 prior.length (by omega), map_zipIdx_ge child prior.length prior.length (Nat.le_refl _)]

theorem Buffer.rollback_zero (buffer : Buffer) :
    (Buffer.rollback buffer 0).toList =
      buffer.toList.map (fun ev => { ev with inSuccessfulCall := false }) := by
  simp only [Buffer.rollback]
  exact map_zipIdx_ge buffer.toList 0 0 (Nat.le_refl 0)

theorem Buffer.contractEvents_mem {buffer : Buffer} {ev : ContractEvent} :
    ev ∈ Buffer.contractEvents buffer ↔
      ev ∈ buffer.toList ∧ ev.inSuccessfulCall = true ∧ ev.isSystem = false := by
  simp [Buffer.contractEvents, List.mem_filter, Bool.and_eq_true]

theorem Buffer.contractEvents_rollback_zero (buffer : Buffer) :
    Buffer.contractEvents (Buffer.rollback buffer 0) = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro ev hMem
  rw [Buffer.contractEvents_mem, Buffer.rollback_zero] at hMem
  obtain ⟨hIn, hSucc, _⟩ := hMem
  obtain ⟨orig, _, rfl⟩ := List.mem_map.mp hIn
  simp at hSucc

theorem Buffer.contractEvents_rollback_append (prior child : List ContractEvent) :
    Buffer.contractEvents (Buffer.rollback ⟨prior ++ child⟩ prior.length) =
      Buffer.contractEvents ⟨prior⟩ := by
  simp only [Buffer.contractEvents, Buffer.rollback_append, List.filter_append]
  have hEmpty : (child.map (fun ev => { ev with inSuccessfulCall := false })).filter
      (fun ev => ev.inSuccessfulCall && !ev.isSystem) = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro ev hMem
    rw [List.mem_filter] at hMem
    obtain ⟨hIn, hPred⟩ := hMem
    obtain ⟨orig, _, rfl⟩ := List.mem_map.mp hIn
    simp at hPred
  simp [hEmpty]

end SorobanLean.Host.Events
