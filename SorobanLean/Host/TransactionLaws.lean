import SorobanLean.Host.StorageFrame

/-!
Atomic execution of decoded host actions. The ledger savepoint covers attempted
actions inside one transaction. A certified dispatch action additionally has an
append-only diagnostic log, so we can recover the committed-event projection.
These laws use restored storage and do not account for metering.
-/
namespace SorobanLean.Host.TransactionLaws

open LedgerState

variable {α β : Type} {s t : State} {x : α} {y : β} {e : HostError}

theorem successful_ledger {a : ExceptT HostError (StateM State) α}
    (h : runTx a s = (.ok x, t)) : a.run s = (.ok x, t) := by
  unfold runTx at h
  split at h <;> cases h
  assumption

theorem failed_savepoint {a : ExceptT HostError (StateM State) α}
    (h : runTx a s = (.error e, t)) :
    ∃ attempted, a.run s = (.error e, attempted) ∧ t = rollbackChild s attempted := by
  unfold runTx at h
  split at h <;> cases h
  exact ⟨_, by assumption, rfl⟩

theorem failed_ledger {a : ExceptT HostError (StateM State) α}
    (h : runTx a s = (.error e, t)) :
    t.store = s.store ∧ t.contractTtl = s.contractTtl ∧ t.classic = s.classic := by
  obtain ⟨_, _, rfl⟩ := failed_savepoint h
  exact ⟨rfl, rfl, rfl⟩

variable {a : Dispatch.Action α} {f : α → Dispatch.Action β}

theorem success (h : runTx a.toLedger s = (.ok x, t)) : a.run s = (.ok x, t) :=
  successful_ledger h

theorem commit (h : a.run s = (.ok x, t)) : runTx a.toLedger s = (.ok x, t) := by
  simp [runTx, Dispatch.Action.toLedger, ExceptT.run, h]

theorem failure (h : runTx a.toLedger s = (.error e, t)) : Rollback s t := by
  obtain ⟨failed, ha, rfl⟩ := failed_savepoint h
  change a.run s = (.error e, failed) at ha
  obtain ⟨tail, he⟩ := (a.effects s).log
  rw [ha] at he
  exact rollback_of_append s failed tail he

/-- Decompose the committed execution at its actual intermediate state. -/
theorem bind_success :
    runTx (a >>= f).toLedger s = (.ok y, t) ↔
      ∃ v mid, a.run s = (.ok v, mid) ∧ (f v).run mid = (.ok y, t) := by
  constructor
  · intro h
    have ran := success h
    change (Dispatch.Action.bind a f).run s = _ at ran
    simp only [Dispatch.Action.bind] at ran
    split at ran
    · cases ran
    · exact ⟨_, _, by assumption, ran⟩
  · rintro ⟨v, mid, ha, hf⟩
    apply commit
    simp [Bind.bind, Dispatch.Action.bind, ha, hf]

/-- A later failure restores the original savepoint even if the first
action changed the ledger or published events. -/
theorem bind_failure {mid failed : State}
    (ha : a.run s = (.ok x, mid)) (hf : (f x).run mid = (.error e, failed)) :
    runTx (a >>= f).toLedger s = (.error e, rollbackChild s failed) ∧
    Rollback s (rollbackChild s failed) := by
  have ran : runTx (a >>= f).toLedger s = (.error e, rollbackChild s failed) := by
    simp [runTx, Dispatch.Action.toLedger, ExceptT.run, Bind.bind, Dispatch.Action.bind, ha, hf]
  exact ⟨ran, failure ran⟩

abbrev Slot := Storage.Slot Auth.ContractId RuntimeVal

variable {ctx : Context} {d : Storage.Durability} {key value : RuntimeVal}

/-- Extract the checked storage primitive from a successful ledger write. -/
theorem put_storage (h : putContractData ctx s d key value = .ok t) :
    Storage.putContractData ctx.storage s.store d key value = .ok t.store ∧
    t.contractTtl = projectReferences t.store s.contractTtl := by
  obtain ⟨store, hv, heq⟩ := successfulBind h
  cases heq
  obtain ⟨_, _, hp⟩ := successfulBind (mapError_eq_ok hv)
  exact ⟨mapError_eq_ok hp, rfl⟩

/-- Raw slot postcondition. It includes the lifetime and every untouched
entry, regardless of whether an earlier write already occupied the slot. -/
theorem put_effect (h : putContractData ctx s d key value = .ok t) :
    let slot := ctx.storage.slot d key
    Storage.valueAt t.store slot = some value ∧
    Storage.ttlAt t.store slot =
      (s.store slot).elim (ctx.storage.ttlForNewEntry d) Storage.Entry.liveUntilLedger ∧
    ∀ q, q ≠ slot → t.store q = s.store q :=
  Storage.put_contract_data_effect _ _ _ _ _ _ (put_storage h).1

private theorem projected_present {store : Store} {ledger : ContractTtl.State} {q : Slot}
    {entry : Storage.Entry RuntimeVal} (h : store q = some entry) :
    projectStorage (projectReferences store ledger) store q = some entry := by
  unfold projectStorage
  cases hr : refOfSlot q with
  | none => exact h
  | some ref =>
    rcases q with ⟨id, dur, k⟩
    cases dur <;> try contradiction
    cases k <;> try contradiction
    cases hr
    rcases entry with ⟨v, ttl⟩
    simp only [ContractTtl.slot, projectReferences, slotOfRef, h]
    cases v <;> rfl

/-- The actual dispatcher reads the just-written value, including through
the shared projected view used for executable reference entries. -/
theorem read_after_put (h : putContractData ctx s d key value = .ok t) :
    (Dispatch.Action.read ctx d key).run t = (.ok value, t) := by
  obtain ⟨wrote, projected⟩ := put_storage h
  have access := Storage.enforce_read_of_write _ _
    (Storage.write_access_of_put_contract_data_ok _ _ _ _ _ _ wrote)
  have seen := (put_effect h).1
  unfold Storage.valueAt at seen
  cases hs : t.store (ctx.storage.slot d key) with
  | none => simp [hs] at seen
  | some entry =>
    simp [hs] at seen
    simp only [Dispatch.Action.read, Storage.get_contract_data_spec, access, Storage.valueAt,
      projected, projected_present (ledger := s.contractTtl) hs, Option.map_some, seen]
    rfl

theorem put_run_iff :
    (Dispatch.Action.put ctx d key value).run s = (.ok (), t) ↔
      putContractData ctx s d key value = .ok t := by
  cases h : putContractData ctx s d key value <;> simp [Dispatch.Action.put, h]

/-- End-to-end write and immediate read, committed together. -/
theorem put_read_commit (h : putContractData ctx s d key value = .ok t) :
    runTx (Dispatch.Action.put ctx d key value >>= fun _ =>
      Dispatch.Action.read ctx d key).toLedger s = (.ok value, t) :=
  bind_success.mpr ⟨(), t, put_run_iff.mpr h, read_after_put h⟩

/-- Two committed writes, observed at any slot. A shared key is allowed.
No access or validation assumption is needed beyond actual transaction success. -/
theorem two_puts {c : Context} {d' : Storage.Durability} {k v : RuntimeVal}
    (h : runTx (Dispatch.Action.put ctx d key value >>= fun _ =>
      Dispatch.Action.put c d' k v).toLedger s = (.ok (), t))
    (q : Slot) :
    Storage.valueAt t.store q =
      if q = c.storage.slot d' k then some v
      else if q = ctx.storage.slot d key then some value else Storage.valueAt s.store q := by
  obtain ⟨⟨⟩, mid, first, second⟩ := bind_success.mp h
  have a₁ := put_effect (put_run_iff.mp first)
  have a₂ := put_effect (put_run_iff.mp second)
  split
  · subst q
    exact a₂.1
  · rename_i h₂
    have eq : Storage.valueAt t.store q = Storage.valueAt mid.store q :=
      congrArg (Option.map Storage.Entry.value) (a₂.2.2 q h₂)
    rw [eq]
    split
    · subst q
      exact a₁.1
    · rename_i h₁
      exact congrArg (Option.map Storage.Entry.value) (a₁.2.2 q h₁)

/-- Frame condition on one raw data entry (including its lifetime). It is
enough to prove this on successful runs. Failure uses the ledger savepoint. -/
def Frames (q : Slot) (action : Dispatch.Action α) : Prop :=
  ∀ ⦃before after result⦄, action.run before = (.ok result, after) →
    after.store q = before.store q

variable {q : Slot}

theorem Frames.run (frame : Frames q a) (start : State) :
    (runTx a.toLedger start).2.store q = start.store q := by
  cases h : runTx a.toLedger start with
  | mk result after =>
    cases result with
    | ok => exact frame (success h)
    | error => exact congrFun (failure h).store q

/-- At ordinary slots the raw frame guarantee transfers to SDK-visible
storage. Executable reference slots require tracking the TTL ledger as well. -/
theorem Frames.visible (frame : Frames q a) (ordinary : refOfSlot q = none) (start : State) :
    let final := (runTx a.toLedger start).2
    projectStorage final.contractTtl final.store q =
      projectStorage start.contractTtl start.store q := by
  simp only [projectStorage, ordinary]
  exact frame.run start

theorem Frames.bind (ha : Frames q a) (hf : ∀ v, Frames q (f v)) :
    Frames q (a >>= f) := by
  intro before after result ran
  obtain ⟨v, mid, first, second⟩ := bind_success.mp (commit ran)
  exact (hf v second).trans (ha first)

theorem Frames.put (other : q ≠ ctx.storage.slot d key) :
    Frames q (Dispatch.Action.put ctx d key value) := by
  intro before after result ran
  simp only [Dispatch.Action.put] at ran
  split at ran
  · cases ran
  · cases ran
    exact (put_effect (by assumption)).2.2 q other

theorem Frames.read : Frames q (Dispatch.Action.read ctx d key) := by
  intro before after result ran
  exact congrArg (fun state : State => state.store q) (congrArg Prod.snd ran).symm

theorem Frames.publish {topics : List RuntimeVal} :
    Frames q (Dispatch.Action.publish ctx topics value) := by
  intro before after result ran
  cases ran
  rfl

theorem Frames.ret : Frames q (Dispatch.Action.ret x) := by
  intro before after result ran
  cases ran
  rfl

theorem Frames.fail : Frames q (Dispatch.Action.fail (α := α) e) := by
  intro before after result ran
  cases ran

end SorobanLean.Host.TransactionLaws
#assert_module_standard_axioms
