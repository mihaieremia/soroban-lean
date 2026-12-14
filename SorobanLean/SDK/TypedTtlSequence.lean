import SorobanLean.SDK.TypedStorageLaws
import SorobanLean.SDK.WriteSequence

/-! Ordered data TTL extensions in a single transaction on the restored ledger.
A successful batch folds the exact threshold and limited rules from the
deadline actually stored after the write. A failure identifies the first
rejected extension and rolls back both storage projections. Instance/code
extensions use the separate InstanceTtl path. The ledger context is fixed. -/
namespace SorobanLean.SDK.TypedStorage.Cell
open SorobanLean.Host Host.LedgerState Invocation
variable {K V : Type} (c : Cell K V) {s t : State} {e : HostError}

def extendMany : List ContractTtl.Extension → Action Unit
  | [] => pure ()
  | ext :: tail => c.extend ext >>= fun _ => extendMany tail

def setAndExtend (v : V) (xs : List ContractTtl.Extension) : Action Unit :=
  c.set v >>= fun _ => c.extendMany xs

theorem extend_other_entry {ext : ContractTtl.Extension}
    (ok : (c.extend ext).run s = (.ok (), t))
    (q : Host.Storage.Slot Auth.ContractId RuntimeVal)
    (ordinary : refOfSlot q = none) (different : q ≠ c.slot) :
    t.store q = s.store q := by
  have step : FrameTtl.step c.ctx s (.data c.d (c.kc.encode c.key) ext) = .ok t :=
    change_success.mp ok
  rw [FrameTtl.step] at step
  obtain ⟨store, raw, eq⟩ := successfulBind step
  cases eq
  have update := mapError_eq_ok raw
  have frame : store q = projectStorage s.contractTtl s.store q := by
    cases ext with
    | threshold => exact Host.Storage.extend_contract_data_ttl_other_slot _ _ _ _ _ _ _ _ update q different
    | limited => exact Host.Storage.extend_contract_data_ttl_v2_other_slot _ _ _ _ _ _ _ _ _ update q different
  simpa [projectStorage, ordinary] using frame

theorem extendMany_cons {ext : ContractTtl.Extension} {tail : List ContractTtl.Extension}
    (ok : (c.extendMany (ext :: tail)).run s = (.ok (), t)) :
    ∃ mid, (c.extend ext).run s = (.ok (), mid) ∧ (c.extendMany tail).run mid = (.ok (), t) := by
  rw [extendMany, bind_run] at ok
  cases step : (c.extend ext).run s with
  | mk r mid =>
    rw [step] at ok
    cases r with
    | error => cases ok
    | ok => exact ⟨mid, rfl, ok⟩

theorem extendMany_frame {xs : List ContractTtl.Extension}
    (ok : (c.extendMany xs).run s = (.ok (), t))
    (q : Host.Storage.Slot Auth.ContractId RuntimeVal)
    (ordinary : refOfSlot q = none) (different : q ≠ c.slot) :
    t.store q = s.store q := by
  induction xs generalizing s with
  | nil => cases ok; rfl
  | cons ext tail ih =>
    obtain ⟨mid, step, rest⟩ := c.extendMany_cons ok
    exact (ih rest).trans (c.extend_other_entry step q ordinary different)

theorem extendMany_effect {xs : List ContractTtl.Extension}
    (ordinary : refOfSlot c.slot = none)
    (ok : (c.extendMany xs).run s = (.ok (), t)) :
    c.read t = c.read s ∧ c.present t = c.present s ∧
    ∀ raw old, s.store c.slot = some ⟨raw, some old⟩ →
      old.toNat ≤ (xs.foldl (InstanceTtl.deadline c.ctx.time) old).toNat ∧
      t.store c.slot = some ⟨raw, some (xs.foldl (InstanceTtl.deadline c.ctx.time) old)⟩ := by
  induction xs generalizing s with
  | nil =>
    cases ok
    exact ⟨rfl, rfl, fun _ _ h => ⟨Nat.le_refl _, h⟩⟩
  | cons ext tail ih =>
    obtain ⟨mid, step, rest⟩ := c.extendMany_cons ok
    obtain ⟨read, has, effect⟩ := ih rest
    obtain ⟨same, present⟩ := c.extend_preserves_reads c ordinary step
    refine ⟨read.trans same, has.trans present, ?_⟩
    intro raw old initial
    obtain ⟨_, _, found, _, mono, next⟩ := c.extend_ordinary ordinary step
    rw [initial] at found
    cases found
    obtain ⟨later, final⟩ := effect _ _ next
    exact ⟨Nat.le_trans mono later, final⟩

theorem extendMany_failure {xs : List ContractTtl.Extension}
    (failed : (c.extendMany xs).run s = (.error e, t)) :
    ∃ prior ext suffix, xs = prior ++ ext :: suffix ∧
      (c.extendMany prior).run s = (.ok (), t) ∧
      FrameTtl.step c.ctx t (.data c.d (c.kc.encode c.key) ext) = .error e := by
  induction xs generalizing s with
  | nil => cases failed
  | cons x tail ih =>
    rw [extendMany, bind_run] at failed
    cases step : (c.extend x).run s with
    | mk r mid =>
      rw [step] at failed
      cases r with
      | error err =>
        cases failed
        obtain ⟨bad, rfl⟩ := c.extend_failure.mp step
        exact ⟨[], x, tail, rfl, rfl, bad⟩
      | ok =>
        obtain ⟨prior, ext, suffix, eq, done, bad⟩ := ih failed
        refine ⟨x :: prior, ext, suffix, by rw [eq]; rfl, ?_, bad⟩
        rw [extendMany, bind_run, step]
        exact done

theorem setAndExtend_commit {v : V} {ext : ContractTtl.Extension} {tail : List ContractTtl.Extension}
    (ordinary : refOfSlot c.slot = none)
    (ok : runTx (c.setAndExtend v (ext :: tail)) s = (.ok (), t)) :
    c.read t = .ok (some v) ∧
    (∃ old, (s.store c.slot).elim (c.ctx.storage.ttlForNewEntry c.d)
        Host.Storage.Entry.liveUntilLedger = some old ∧
      c.ctx.time.sequence.toNat ≤ old.toNat ∧
      old.toNat ≤ ((ext :: tail).foldl (InstanceTtl.deadline c.ctx.time) old).toNat ∧
      t.store c.slot = some ⟨c.vc.encode v,
        some ((ext :: tail).foldl (InstanceTtl.deadline c.ctx.time) old)⟩) ∧
    ∀ q, refOfSlot q = none → q ≠ c.slot → t.store q = s.store q := by
  obtain ⟨mid, saved, rest⟩ := split_write c v (rest := c.extendMany (ext :: tail)) (commit_run ok)
  obtain ⟨read, _, effect⟩ := c.extendMany_effect ordinary rest
  obtain ⟨_, first, _⟩ := c.extendMany_cons rest
  obtain ⟨raw, old, found, live, _, _⟩ := c.extend_ordinary ordinary first
  obtain ⟨_, ttl, frame, _⟩ := EffectfulStorage.stored_value
    (kc := c.kc) (vc := c.vc) (c.set_success.mp saved)
  change Host.Storage.ttlAt mid.store c.slot = _ at ttl
  rw [Host.Storage.ttlAt, found] at ttl
  have payload : raw = c.vc.encode v := by
    have write := (c.set_exact.mp saved).2.2
    rw [← write] at found
    simp [written] at found
    exact found.1.symm
  subst raw
  exact ⟨read.trans (c.set_readback saved),
    ⟨old, ttl.symm, live, effect _ _ found⟩,
    fun q plain ne => (c.extendMany_frame rest q plain ne).trans (frame q ne)⟩

theorem setAndExtend_rollback {v : V} {xs : List ContractTtl.Extension}
    (failed : runTx (c.setAndExtend v xs) s = (.error e, t)) :
    t.store = s.store ∧ t.contractTtl = s.contractTtl ∧
      ((c.put v s = .error e ∧ t = rollbackChild s s) ∨
       ∃ mid staged prior ext suffix, c.put v s = .ok mid ∧ xs = prior ++ ext :: suffix ∧
         (c.extendMany prior).run mid = (.ok (), staged) ∧
         FrameTtl.step c.ctx staged (.data c.d (c.kc.encode c.key) ext) = .error e ∧
         t = rollbackChild s staged) := by
  obtain ⟨store, refs⟩ := failed_storage failed
  refine ⟨store, refs, ?_⟩
  unfold runTx setAndExtend at failed
  rw [bind_run] at failed
  cases save : (c.set v).run s with
  | mk result mid =>
    rw [save] at failed
    cases result with
    | error err =>
      cases failed
      obtain ⟨bad, rfl⟩ := c.set_failure.mp save
      exact .inl ⟨bad, rfl⟩
    | ok =>
      cases run : (c.extendMany xs).run mid with
      | mk res staged =>
        simp only [run] at failed
        cases res with
        | ok => cases failed
        | error =>
          cases failed
          obtain ⟨prior, ext, suffix, eq, done, bad⟩ := c.extendMany_failure run
          exact .inr ⟨mid, staged, prior, ext, suffix, c.set_success.mp save, eq, done, bad, rfl⟩

end SorobanLean.SDK.TypedStorage.Cell
#assert_module_standard_axioms
