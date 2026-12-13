import SorobanLean.SDK.TypedStorage
import SorobanLean.SDK.InstanceTtl

/-!
Reusable laws over decoded, restored ledger cells. Pointwise reads keep
absence, host errors and conversion failures separate. The callback in
tryUpdate executes in the caller's ledger state; its independent effects
survive an ordinary application error. Only outer failure invokes rollback.
Theorems about successful writes include executable-reference validation.
-/
namespace SorobanLean.SDK.TypedStorage.Cell

open SorobanLean.Host SorobanLean.Host.LedgerState
open SorobanLean.SDK.StorageCodecs SorobanLean.SDK.Invocation

variable {κ ν κ' ν' ε : Type} (c : Cell κ ν)
variable {s t : State} {v : ν} {e : HostError}

theorem read_spec (s : State) :
    c.read s =
      match Host.Storage.enforce c.ctx.storage c.slot .readOnly with
      | .error err => .error (HostError.ofStorageError err)
      | .ok () =>
        match Host.Storage.valueAt s.store c.slot with
        | none => .ok none
        | some raw => (c.vc.decode raw).map some := by
  simp only [read, ledgerGet, SDK.Storage.get_spec, toStorageCodec, slot]
  cases Host.Storage.enforce c.ctx.storage (c.ctx.storage.slot c.d (c.kc.encode c.key)) .readOnly with
  | error => rfl
  | ok =>
    cases Host.Storage.valueAt s.store (c.ctx.storage.slot c.d (c.kc.encode c.key)) with
    | none => rfl
    | some raw => cases h : c.vc.decode raw <;> simp [Except.map, Except.mapError, ofSdkStorageError, h]

theorem present_spec (s : State) :
    c.present s = ((Host.Storage.enforce c.ctx.storage c.slot .readOnly).map
      (fun _ => (Host.Storage.valueAt s.store c.slot).isSome)).mapError HostError.ofStorageError := by
  simp only [present, ledgerHas, SDK.Storage.has_spec, Host.Storage.has_contract_data_spec,
    toStorageCodec, slot]

/-- A present value that cannot be decoded never becomes a missing entry. -/
theorem invalid_value {raw : RuntimeVal}
    (access : Host.Storage.enforce c.ctx.storage c.slot .readOnly = .ok ())
    (stored : Host.Storage.valueAt s.store c.slot = some raw)
    (invalid : c.vc.decode raw = .error e) :
    c.has.run s = (.ok true, s) ∧ c.get.run s = (.error e, s) := by
  rw [c.has_run, c.get_run, c.read_spec, c.present_spec, access, stored]
  simp [invalid, Except.map, Except.mapError]

/-- Exact state change on success. A pre-existing entry retains its own TTL. -/
def written (s : State) (v : ν) : State :=
  let ttl := (s.store c.slot).elim (c.ctx.storage.ttlForNewEntry c.d) Host.Storage.Entry.liveUntilLedger
  let store := Host.Storage.updateSlot s.store c.slot (some ⟨c.vc.encode v, ttl⟩)
  {s with store, contractTtl := projectReferences store s.contractTtl}

def validated (s : State) (v : ν) :=
  ContractTtl.validatePutContractData c.ctx.ttlContext s.contractTtl c.d
    (c.kc.encode c.key) (c.vc.encode v)

theorem put_spec (s : State) (v : ν) :
    c.put v s =
      match c.validated s v with
      | .error err => .error (HostError.ofContractTtlError err)
      | .ok () =>
        match Host.Storage.enforce c.ctx.storage c.slot .readWrite with
        | .error err => .error (HostError.ofStorageError err)
        | .ok () => .ok (c.written s v) := by
  simp only [put, putContractData, ContractTtl.putContractDataVal, Host.Storage.put_contract_data_spec,
    validated, slot]
  cases ContractTtl.validatePutContractData c.ctx.ttlContext s.contractTtl c.d
    (c.kc.encode c.key) (c.vc.encode v) with
  | error => rfl
  | ok =>
    cases Host.Storage.enforce c.ctx.storage (c.ctx.storage.slot c.d (c.kc.encode c.key)) .readWrite <;> rfl

theorem delete_spec (s : State) :
    c.delete s =
      match ContractTtl.validateDelContractData (c.kc.encode c.key) with
      | .error err => .error (HostError.ofContractTtlError err)
      | .ok () =>
        match Host.Storage.enforce c.ctx.storage c.slot .readWrite with
        | .error err => .error (HostError.ofStorageError err)
        | .ok () => .ok {s with store := Host.Storage.updateSlot s.store c.slot none} := by
  simp only [delete, delContractData, ContractTtl.delContractDataVal, Host.Storage.del_contract_data_spec,
    slot]
  cases ContractTtl.validateDelContractData (c.kc.encode c.key) with
  | error => rfl
  | ok =>
    cases Host.Storage.enforce c.ctx.storage (c.ctx.storage.slot c.d (c.kc.encode c.key)) .readWrite <;> rfl

theorem set_exact :
    (c.set v).run s = (.ok (), t) ↔
      c.validated s v = .ok () ∧ Host.Storage.enforce c.ctx.storage c.slot .readWrite = .ok () ∧
        c.written s v = t := by
  rw [c.set_success, c.put_spec]
  cases c.validated s v <;> cases Host.Storage.enforce c.ctx.storage c.slot .readWrite <;> simp

theorem remove_exact :
    c.remove.run s = (.ok (), t) ↔
      ContractTtl.validateDelContractData (c.kc.encode c.key) = .ok () ∧
      Host.Storage.enforce c.ctx.storage c.slot .readWrite = .ok () ∧
      {s with store := Host.Storage.updateSlot s.store c.slot none} = t := by
  rw [c.remove_success, c.delete_spec]
  cases ContractTtl.validateDelContractData (c.kc.encode c.key) <;>
    cases Host.Storage.enforce c.ctx.storage c.slot .readWrite <;> simp

/-- All successful data extension paths require a live entry in the restored
reference projection, including the no-op and clamped cases. -/
theorem extend_deadline {ext : ContractTtl.Extension}
    (ok : (c.extend ext).run s = (.ok (), t)) :
    InstanceTtl.Extended c.ctx.time ext (projectStorage s.contractTtl s.store c.slot)
      (t.store c.slot) := by
  have step : FrameTtl.step c.ctx s (.data c.d (c.kc.encode c.key) ext) = .ok t :=
    change_success.mp ok
  rw [FrameTtl.step] at step
  obtain ⟨_, h, eq⟩ := successfulBind step
  cases eq
  have raw := mapError_eq_ok h
  cases ext with
  | threshold => exact InstanceTtl.threshold_extended raw
  | limited => exact InstanceTtl.limited_extended raw

theorem extend_ordinary {ext : ContractTtl.Extension}
    (ordinary : refOfSlot c.slot = none)
    (ok : (c.extend ext).run s = (.ok (), t)) :
    ∃ value old, s.store c.slot = some ⟨value, some old⟩ ∧
      c.ctx.time.sequence.toNat ≤ old.toNat ∧
      old.toNat ≤ (InstanceTtl.deadline c.ctx.time old ext).toNat ∧
      t.store c.slot = some ⟨value, some (InstanceTtl.deadline c.ctx.time old ext)⟩ := by
  obtain ⟨value, old, found, live, done⟩ := c.extend_deadline ok
  simp [projectStorage, ordinary] at found
  exact ⟨value, old, found, live, InstanceTtl.deadline_mono _ _ _, done⟩

theorem extend_failure {ext : ContractTtl.Extension} :
    (c.extend ext).run s = (.error e, t) ↔
      FrameTtl.step c.ctx s (.data c.d (c.kc.encode c.key) ext) = .error e ∧ s = t :=
  change_failure

theorem extend_preserves_reads (other : Cell κ' ν') {ext : ContractTtl.Extension}
    (ordinary : refOfSlot other.slot = none)
    (ok : (c.extend ext).run s = (.ok (), t)) :
    other.read t = other.read s ∧ other.present t = other.present s := by
  have eq := FrameTtl.data_preserves_values (change_success.mp ok) other.slot
  have same : Host.Storage.valueAt t.store other.slot = Host.Storage.valueAt s.store other.slot := by
    rw [eq]
    simp [Host.Storage.valueAt, projectStorage, ordinary]
  rw [other.read_spec, other.read_spec, other.present_spec, other.present_spec, same]
  exact ⟨rfl, rfl⟩

theorem bind_run {α β : Type} (a : Action α) (f : α → Action β) (state : State) :
    (a >>= f).run state =
      match a.run state with
      | (.error err, after) => (.error err, after)
      | (.ok x, after) => (f x).run after := by
  change (ExceptT.bind a f).run state = _
  unfold ExceptT.bind ExceptT.mk ExceptT.run
  simp only [bind, StateT.bind]
  cases a state with
  | mk res after => cases res <;> rfl

theorem change_run (f : State → Except HostError State) (state : State) :
    (change f).run state =
      match f state with
      | .error e => (.error e, state)
      | .ok t => (.ok (), t) := by
  cases h : f state <;> simp [change, ExceptT.run, LedgerState.liftExcept, h, Except.map]

/-- Desugaring the SDK closure helpers into typed reads, callback execution
and a final write preserves their entire action, including all error paths. -/
theorem tryUpdate_bind (f : Option ν → Action (Except ε ν)) :
    c.tryUpdate f = (do
      let previous ← c.get
      let value ← f previous
      match value with
      | .error reason => return .error reason
      | .ok v => c.set v; return .ok v) := by
  funext state
  apply show (∀ (a b : Action (Except ε ν)), a.run state = b.run state → a state = b state) from
    fun _ _ h => h
  simp only [bind_run, c.get_run, tryUpdate, read]
  conv => lhs; unfold ExceptT.run EffectfulStorage.tryUpdate
  cases ledgerGet c.ctx state c.d c.kc c.vc c.key with
  | error => rfl
  | ok old =>
    simp only
    cases (f old).run state with
    | mk result after =>
      cases result with
      | error => rfl
      | ok value =>
        cases value with
        | error => rfl
        | ok v =>
          simp only [bind_run, set, change_run, put]
          cases putContractData c.ctx after c.d (c.kc.encode c.key) (c.vc.encode v) <;> rfl

theorem update_bind (f : Option ν → Action ν) :
    c.update f = (do
      let previous ← c.get
      let v ← f previous
      c.set v
      return v) := by
  funext state
  apply show (∀ (a b : Action ν), a.run state = b.run state → a state = b state) from
    fun _ _ h => h
  unfold update
  rw [EffectfulStorage.update_execution]
  simp only [bind_run, c.get_run, read, set, change_run, put]
  unfold ExceptT.run
  cases ledgerGet c.ctx state c.d c.kc c.vc c.key with
  | error => rfl
  | ok old =>
    simp only
    cases f old state with
    | mk result after =>
      cases result with
      | error => rfl
      | ok v =>
        simp only
        cases putContractData c.ctx after c.d (c.kc.encode c.key) (c.vc.encode v) <;> rfl

variable {cb : Option ν → Action (Except ε ν)} {f : Option ν → Action ν}

theorem update_success :
    (c.update f).run s = (.ok v, t) ↔
      ∃ old after, c.read s = .ok old ∧ (f old).run s = (.ok v, after) ∧
        (c.set v).run after = (.ok (), t) := by
  unfold update
  rw [EffectfulStorage.update_execution]
  constructor
  · intro h
    split at h
    · cases h
    next old read =>
      split at h
      · cases h
      next value after run =>
        split at h
        · cases h
        next out written =>
          cases h
          exact ⟨old, after, read, run, c.set_success.mpr written⟩
  · rintro ⟨old, after, read, run, written⟩
    have saved := c.set_success.mp written
    unfold Cell.read at read
    unfold put at saved
    simp only [read, run, saved]

theorem update_failure :
    (c.update f).run s = (.error e, t) ↔
      (c.read s = .error e ∧ s = t) ∨
      ∃ old, c.read s = .ok old ∧
        ((f old).run s = (.error e, t) ∨
          ∃ v, (f old).run s = (.ok v, t) ∧ c.put v t = .error e) := by
  unfold update
  rw [EffectfulStorage.update_execution]
  constructor
  · intro h
    split at h
    next err read =>
      cases h
      exact .inl ⟨read, rfl⟩
    next old read =>
      refine .inr ⟨old, read, ?_⟩
      split at h
      next err after run =>
        cases h
        exact .inl run
      next v after run =>
        split at h
        next err failed =>
          cases h
          exact .inr ⟨v, run, failed⟩
        · cases h
  · rintro (⟨read, rfl⟩ | ⟨old, read, run | ⟨v, run, failed⟩⟩)
    · rw [show ledgerGet _ _ _ _ _ _ = _ from read]
    · unfold Cell.read at read
      simp only [read, run]
    · unfold Cell.read at read
      unfold put at failed
      simp only [read, run, failed]

theorem tryUpdate_success :
    (c.tryUpdate cb).run s = (.ok (.ok v), t) ↔
      ∃ old after, c.read s = .ok old ∧ (cb old).run s = (.ok (.ok v), after) ∧
        (c.set v).run after = (.ok (), t) := by
  simp only [c.set_success]
  exact EffectfulStorage.success_iff

/-- Only three stages can produce an outer error. In each case the error
and the state at the point of failure agree exactly. -/
theorem tryUpdate_failure :
    (c.tryUpdate cb).run s = (.error e, t) ↔
      (c.read s = .error e ∧ s = t) ∨
      ∃ old, c.read s = .ok old ∧
        ((cb old).run s = (.error e, t) ∨
          ∃ v, (cb old).run s = (.ok (.ok v), t) ∧ c.put v t = .error e) := by
  constructor
  · intro h
    unfold tryUpdate ExceptT.run EffectfulStorage.tryUpdate at h
    split at h
    next err read =>
      cases h
      exact .inl ⟨read, rfl⟩
    next old read =>
      refine .inr ⟨old, read, ?_⟩
      split at h
      next err after run =>
        cases h
        exact .inl run
      · cases h
      next v after run =>
        split at h
        next err failed =>
          cases h
          exact .inr ⟨v, run, failed⟩
        · cases h
  · rintro (⟨read, rfl⟩ | ⟨old, read, run | ⟨v, run, failed⟩⟩)
    · exact EffectfulStorage.read_failure cb read
    · exact EffectfulStorage.callback_failure read run
    · exact EffectfulStorage.write_failure read run failed

theorem tryUpdate_rejected {reason : ε} :
    (c.tryUpdate cb).run s = (.ok (.error reason), t) ↔
      ∃ old, c.read s = .ok old ∧ (cb old).run s = (.ok (.error reason), t) := by
  constructor
  · intro h
    unfold tryUpdate ExceptT.run EffectfulStorage.tryUpdate at h
    split at h
    · cases h
    next old read =>
      split at h
      · cases h
      next err after run =>
        cases h
        exact ⟨old, read, run⟩
      · split at h <;> cases h
  · rintro ⟨old, read, run⟩
    unfold Cell.read at read
    unfold ExceptT.run at run
    simp only [tryUpdate, ExceptT.run, EffectfulStorage.tryUpdate, read, run]

end SorobanLean.SDK.TypedStorage.Cell
#assert_module_standard_axioms
