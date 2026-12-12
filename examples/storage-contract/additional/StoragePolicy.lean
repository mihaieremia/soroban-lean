import GeneratedPersistence

open Aeneas Aeneas.Std Result
open SorobanLean.Host SorobanLeanAeneas
open storage_contract_aeneas StorageContractProof

namespace StoragePolicy

abbrev Key := Storage.Slot Auth.ContractId RuntimeVal
abbrev Snapshot (contract : Auth.ContractId) := {e : EnvState // e.ctx.storage.currentContract = contract}
variable {contract : Auth.ContractId}

def limit (id : Auth.ContractId) : Key := ⟨id, .persistent, .symbol "LIMIT".toUTF8⟩

def observe (s : Snapshot contract) (k : Key) : Option UInt32 :=
  match Storage.valueAt s.val.state.store k with
  | some (.u32 bits) => some ⟨bits⟩
  | _ => none

def pack (v : UInt32) : Std.U32 := ⟨v.toBitVec⟩

def commit (s : Snapshot contract) (state : LedgerState.State) : Snapshot contract :=
  ⟨{ s.val with state }, s.property⟩

/-- Finite unrelated slot edits under the same ledger context. -/
inductive Stable : Snapshot contract → Snapshot contract → Prop
  | refl (s) : Stable s s
  | edit {s t} (prev : Stable s t) (k : Key) (entry : Option (Storage.Entry RuntimeVal))
      (other : k ≠ limit contract) :
      Stable s (commit t { t.val.state with store := Storage.updateSlot t.val.state.store k entry })

theorem unchanged {s t : Snapshot contract} (h : Stable s t) :
    t.val.state.store (limit contract) = s.val.state.store (limit contract) := by
  induction h with
  | refl => rfl
  | edit _ k entry other ih =>
    simp [commit, Storage.updateSlot, Ne.symm other, ih]

/-- The wrapper supplies the status. The atomic core supplies the post-call state. -/
noncomputable def write (s : Snapshot contract) (v : UInt32) : Snapshot contract × Except Unit Unit :=
  let next := (HostBridge.runAtomic runSet s.val (pack v)).2
  let status := match Result.match (LimitContract.set_limit s.val (pack v)) with
    | .ok _ => Except.ok ()
    | _ => Except.error ()
  (commit s next.state, status)

theorem committed {s t : Snapshot contract} {v : UInt32} (h : write s v = (t, .ok ())) :
    set_limit_core s.val (pack v) = ok t.val := by
  unfold write HostBridge.runAtomic runSet LimitContract.set_limit at h
  cases hc : set_limit_core s.val (pack v) using Result.cases <;> simp [hc] at h
  rename_i next
  subst t
  rw [set_core_eq_host] at hc
  obtain ⟨store, hset, rfl⟩ := HostBridge.liftStorageError_env_ok hc
  rfl

theorem restored {s t : Snapshot contract} {v : UInt32} {e : Unit}
    (h : write s v = (t, .error e)) : t = s := by
  unfold write HostBridge.runAtomic runSet LimitContract.set_limit at h
  cases hc : set_limit_core s.val (pack v) using Result.cases <;> simp [hc] at h
  all_goals exact h.symm

theorem raw_write {s t : Snapshot contract} {v : UInt32} (h : write s v = (t, .ok ())) :
    Storage.valueAt t.val.state.store (limit contract) = some (.u32 v.toBitVec) := by
  have hc := committed h
  have eq : limit contract = s.val.ctx.storage.slot .persistent
      (StorageContractModel.limitCodec.encodeKey ()) := by
    unfold limit Storage.Context.slot
    rw [s.property]
    rfl
  rw [eq]
  rw [set_core_eq_host] at hc
  obtain ⟨store, hset, hn⟩ := HostBridge.liftStorageError_env_ok hc
  rw [hn]
  exact (Storage.put_contract_data_effect _ _ _ _ _ _ hset).1

theorem read_after {s t : Snapshot contract} {v : UInt32} (h : write s v = (t, .ok ())) :
    observe t (limit contract) = some v := by
  unfold observe
  rw [raw_write h]

theorem endpoints {s t : Snapshot contract} {v : UInt32} (h : write s v = (t, .ok ())) :
    LimitContract.set_limit s.val (pack v) = ok () ∧
    LimitContract.get_limit t.val = ok (some (pack v)) :=
  ⟨public_set_succeeds_of_core _ _ _ (committed h), next_call_reads_committed _ _ _ (committed h)⟩

/-- Edits to unrelated slots preserve the result of the extracted public getter. -/
theorem laterRead {s t later : Snapshot contract} {v : UInt32}
    (h : write s v = (t, .ok ())) (st : Stable t later) :
    LimitContract.get_limit later.val = ok (some (pack v)) := by
  have ctx : later.val.ctx.storage = t.val.ctx.storage := by
    induction st with
    | refl => rfl
    | edit _ _ _ _ ih => exact ih
  rw [← (endpoints h).2, get_endpoint_eq_host, get_endpoint_eq_host]
  apply HostBridge.storageGet_congr_slot ctx
  simpa [limit, Storage.Context.slot, StorageContractModel.limitCodec, t.property] using unchanged st

theorem frame {s t : Snapshot contract} {v : UInt32} (h : write s v = (t, .ok ()))
    (k : Key) (other : k ≠ limit contract) : t.val.state.store k = s.val.state.store k := by
  apply set_preserves_other_slot s.val t.val (pack v) k _ (committed h)
  simpa [limit, Storage.Context.slot, StorageContractModel.limitCodec, s.property] using other

def empty (contract : Auth.ContractId) (access : Storage.Access) : Snapshot contract :=
  ⟨{ ctx := { storage := ⟨contract, fun _ => some access, 0, 100⟩, source := 2#256 }
     state := {
       store := fun _ => none
       events := #[]
       contractTtl := fun _ => none
       auth := SourceAccountAuth.State.start 2#256 ⟨contract, "set_limit", []⟩ [] } }, rfl⟩

theorem succeeds (id : Auth.ContractId) (v : UInt32) :
    ∃ t, write (empty id .readWrite) v = (t, .ok ()) := by
  obtain ⟨t, h⟩ := set_core_can_succeed (empty id .readWrite).val (pack v) (fun _ => rfl)
  refine ⟨commit (empty id .readWrite) t.state, ?_⟩
  simp [write, HostBridge.runAtomic, runSet, LimitContract.set_limit, h]

theorem denied (id : Auth.ContractId) (v : UInt32) :
    write (empty id .readOnly) v = (empty id .readOnly, .error ()) := by
  have h : set_limit_core (empty id .readOnly).val (pack v) = fail .panic := by
    rw [set_core_eq_host]
    rfl
  simp [write, HostBridge.runAtomic, runSet, LimitContract.set_limit, h]
  rfl

theorem checked (id : Auth.ContractId) :
    PersistenceDraft (Snapshot id) Key Unit (limit id) observe Stable write where
  success _ _ _ h := read_after h
  persistence _ _ _ _ h st := by
    unfold observe Storage.valueAt
    rw [unchanged st]
    exact read_after h
  preservation _ _ _ k h ne := by
    unfold observe Storage.valueAt
    rw [frame h k ne]
  failure _ _ _ _ h k := by rw [restored h]
  witness := by
    obtain ⟨t, h⟩ := succeeds id 7
    exact ⟨_, t, h, Stable.refl t, read_after h⟩

/-- Distinguish a missing slot from a value that the u32 codec cannot decode. -/
def cell (s : Snapshot contract) : Option (Option UInt32) :=
  match Storage.valueAt s.val.state.store (limit contract) with
  | none => some none
  | some (.u32 bits) => some (some ⟨bits⟩)
  | _ => none

noncomputable def read (s : Snapshot contract) : Snapshot contract × Except Unit (Option UInt32) :=
  (s, match Result.match (LimitContract.get_limit s.val) with
    | .ok value => .ok (value.map fun v => ⟨v.bv⟩)
    | _ => .error ())

noncomputable def announce (s : Snapshot contract) (a : Address) (v : UInt32) :
    Snapshot contract × Except Unit Unit :=
  let next := (HostBridge.runAtomic runAnnouncement s.val (a, pack v)).2
  let status := match Result.match (LimitContract.announce_limit s.val a (pack v)) with
    | .ok _ => Except.ok ()
    | _ => Except.error ()
  (commit s next.state, status)

theorem announcement_cell (s : Snapshot contract) (a : Address) (v : UInt32) :
    cell (announce s a v).1 = cell s := by
  simp only [announce, HostBridge.runAtomic, runAnnouncement, announcement_requires_authorization]
  cases ha : HostBridge.requireAuth s.val a using Result.cases <;> simp [bind_ok]
  all_goals try rfl
  rename_i authed
  rw [publish_announcement_eq_host]
  have keep := HostBridge.requireAuth_preserves_non_temp_slots ha (limit contract)
    (by change Storage.Durability.persistent ≠ .temporary; decide)
  simp [HostBridge.emitEvent, bind_ok, cell, commit, Storage.valueAt, keep]

theorem write_failed (s : Snapshot contract) (v : UInt32) (err : Unit)
    (h : (write s v).2 = .error err) : cell (write s v).1 = cell s := by
  have eq : write s v = ((write s v).1, .error err) := by rw [← h]
  exact congrArg cell (restored eq)

theorem stored {s t : Snapshot contract} {v : UInt32} (h : write s v = (t, .ok ())) :
    cell t = some (some v) ∧ (read t).2 = .ok (some v) := by
  simp [cell, raw_write h, read, (endpoints h).2, pack]

theorem readBack (id : Auth.ContractId) :
    ReadBackDraft (Snapshot id) Unit cell read write where
  success _ _ _ h := stored h
  failure := write_failed
  witness := by
    obtain ⟨t, h⟩ := succeeds id 7
    exact ⟨_, t, h, (stored h).2⟩

theorem typedSlot (id : Auth.ContractId) :
    TypedSlotDraft (Snapshot id) Unit cell read write Address announce (empty id .readWrite) where
  initialization := rfl
  witness := by
    obtain ⟨t, h⟩ := succeeds id 7
    exact ⟨t, h, (stored h).1⟩
  preserve_read _ h := h
  failure_read _ _ _ := rfl
  preserve_write s v h := by
    cases hw : write s v with
    | mk t result =>
      cases result with
      | ok _ => simp [(stored hw).1]
      | error err => simpa [restored hw] using h
  failure_write := write_failed
  preserve_announce _ _ _ h := by rw [announcement_cell]; exact h
  failure_announce _ _ _ _ _ := announcement_cell _ _ _

end StoragePolicy
#assert_module_standard_axioms
#emit_soroban_theorem_type StoragePolicy.readBack
#emit_soroban_theorem_type StoragePolicy.typedSlot
#emit_soroban_theorem_type StoragePolicy.checked
#emit_soroban_theorem_type StoragePolicy.endpoints
#emit_soroban_theorem_type StoragePolicy.laterRead
#emit_soroban_theorem_type StoragePolicy.denied
#emit_soroban_theorem_type StoragePolicy.restored

run_cmd do
  let env ← Lean.getEnv
  let some (.defnInfo body) := env.find? ``StoragePolicy.write | throwError "missing call"
  unless body.value.getUsedConstants.contains ``storage_contract_aeneas.LimitContract.set_limit do
    throwError "expected the extracted public set_limit root"
  unless body.value.getUsedConstants.contains ``StorageContractProof.runSet do
    throwError "expected the atomic stateful core"

  let some (.defnInfo getter) := env.find? ``StoragePolicy.read | throwError "missing read"
  unless getter.value.getUsedConstants.contains ``storage_contract_aeneas.LimitContract.get_limit do
    throwError "expected the extracted public get_limit root"
  let some (.defnInfo announce) := env.find? ``StoragePolicy.announce | throwError "missing announcement"
  unless announce.value.getUsedConstants.contains ``storage_contract_aeneas.LimitContract.announce_limit &&
      announce.value.getUsedConstants.contains ``StorageContractProof.runAnnouncement do
    throwError "expected the extracted public announce_limit root and atomic core"
