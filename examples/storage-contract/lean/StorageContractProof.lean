import StorageContractAeneas
import SorobanLean.ProofAudit
import SorobanLeanAeneas.ConcreteWitness

open Aeneas Aeneas.Std Result
open SorobanLean.Host
open SorobanLeanAeneas

namespace StorageContractProof

private abbrev codec := StorageContractModel.limitCodec

/-- The extracted Rust write core is the modeled persistent host write. -/
theorem set_core_eq_host (env : EnvState) (value : Std.U32) :
    storage_contract_aeneas.set_limit_core env value =
      HostBridge.storageSet env .persistent codec () value := by
  simp [storage_contract_aeneas.set_limit_core, storage_contract_aeneas.write_limit,
    storage_contract_aeneas.LIMIT, soroban_sdk_aeneas_shim.Symbol.short,
    soroban_sdk_aeneas_shim.Env.storage_persistent_set]

/-- The extracted public read endpoint is the modeled persistent host read. -/
theorem get_endpoint_eq_host (env : EnvState) :
    storage_contract_aeneas.LimitContract.get_limit env =
      HostBridge.storageGet env .persistent codec () := by
  simp [storage_contract_aeneas.LimitContract.get_limit,
    storage_contract_aeneas.get_limit_core, storage_contract_aeneas.read_limit,
    storage_contract_aeneas.LIMIT, soroban_sdk_aeneas_shim.Symbol.short,
    soroban_sdk_aeneas_shim.Env.storage_persistent_get]

/-- The actual public write endpoint calls the extracted stateful core. -/
theorem public_set_succeeds_of_core (env next : EnvState) (value : Std.U32)
    (hCore : storage_contract_aeneas.set_limit_core env value = ok next) :
    storage_contract_aeneas.LimitContract.set_limit env value = ok () := by
  simp [storage_contract_aeneas.LimitContract.set_limit, hCore]

/-- A writable footprint gives the extracted core a successful execution. -/
theorem set_core_can_succeed (env : EnvState) (value : Std.U32)
    (hPerm : ∀ slot, env.ctx.storage.footprint slot = some .readWrite) :
    ∃ next, storage_contract_aeneas.set_limit_core env value = ok next := by
  have h := ConcreteWitness.storageSet_ok env .persistent codec () value hPerm
  dsimp at h
  obtain ⟨hSet, _⟩ := h
  exact ⟨_, (set_core_eq_host env value).trans hSet⟩

/-- After a successful write, the next public read sees exactly that value. -/
theorem next_call_reads_committed (env next : EnvState) (value : Std.U32)
    (hCore : storage_contract_aeneas.set_limit_core env value = ok next) :
    storage_contract_aeneas.LimitContract.get_limit next = ok (some value) := by
  rw [get_endpoint_eq_host, set_core_eq_host] at *
  exact HostBridge.storageGet_after_set hCore
    (StorageContractModel.limitCodec_roundtrip value)

/-- A successful write leaves every other storage slot untouched. -/
theorem set_preserves_other_slot (env next : EnvState) (value : Std.U32)
    (slot : Storage.Slot Auth.ContractId RuntimeVal)
    (hOther : slot ≠ env.ctx.storage.slot .persistent (codec.encodeKey ()))
    (hCore : storage_contract_aeneas.set_limit_core env value = ok next) :
    next.state.store slot = env.state.store slot := by
  rw [set_core_eq_host] at hCore
  exact HostBridge.storageSet_preserves_other_slots hCore slot hOther

/-- Consecutive commits each become visible to the following public read. -/
theorem two_sets_read_each (start middle finish : EnvState) (first second : Std.U32)
    (hFirst : storage_contract_aeneas.set_limit_core start first = ok middle)
    (hSecond : storage_contract_aeneas.set_limit_core middle second = ok finish) :
    storage_contract_aeneas.LimitContract.get_limit middle = ok (some first) ∧
    storage_contract_aeneas.LimitContract.get_limit finish = ok (some second) :=
  ⟨next_call_reads_committed start middle first hFirst,
   next_call_reads_committed middle finish second hSecond⟩

/-- Run the extracted write core as a transaction with an explicit commit. -/
def runSet (env : EnvState) (value : Std.U32) : Result (Unit × EnvState) := do
  let next ← storage_contract_aeneas.set_limit_core env value
  ok ((), next)

/-- The modeled transaction commits the state read by the next public call. -/
theorem atomic_set_commits_and_next_reads (env next : EnvState) (value : Std.U32)
    (hCore : storage_contract_aeneas.set_limit_core env value = ok next) :
    HostBridge.runAtomic runSet env value = (ok (), next) ∧
    storage_contract_aeneas.LimitContract.get_limit next = ok (some value) := by
  have hRun : runSet env value = ok ((), next) := by simp [runSet, hCore]
  exact ⟨HostBridge.runAtomic_ok hRun,
    next_call_reads_committed env next value hCore⟩

/-- A failed write transaction leaves the original state committed. -/
theorem failed_set_rolls_back (env : EnvState) (value : Std.U32) (err : Error)
    (hFail : storage_contract_aeneas.set_limit_core env value = fail err) :
    HostBridge.runAtomic runSet env value = (fail err, env) := by
  apply HostBridge.runAtomic_fail_rolls_back
  simp [runSet, hFail]

/-- The modeled persistent slot is absent or contains a raw Soroban u32. -/
def limitSlotValue (env : EnvState) : Option RuntimeVal :=
  Storage.valueAt env.state.store (env.ctx.storage.slot .persistent (codec.encodeKey ()))

def LimitTyped (env : EnvState) : Prop :=
  limitSlotValue env = none ∨ ∃ bits : BitVec 32, limitSlotValue env = some (.u32 bits)

/-- In the deployment model the persistent slot starts empty. -/
theorem empty_limit_is_typed (env : EnvState) (empty : limitSlotValue env = none) :
    LimitTyped env :=
  Or.inl empty

theorem set_core_establishes_limit_type (env next : EnvState) (value : Std.U32)
    (hCore : storage_contract_aeneas.set_limit_core env value = ok next) :
    LimitTyped next := by
  rw [set_core_eq_host] at hCore
  obtain ⟨store, hSet, rfl⟩ := HostBridge.liftStorageError_env_ok hCore
  exact Or.inr ⟨value.bv, (Storage.put_contract_data_effect _ _ _ _ _ _ hSet).1⟩

/-- Successful reads return the value and leave the modeled environment unchanged. -/
def runGet (env : EnvState) (_ : Unit) : Result (Option Std.U32 × EnvState) := do
  let value ← storage_contract_aeneas.LimitContract.get_limit env
  ok (value, env)

theorem get_limit_preserves_type (env : EnvState) (typed : LimitTyped env) :
    LimitTyped (HostBridge.runAtomic runGet env ()).2 := by
  unfold HostBridge.runAtomic runGet
  cases storage_contract_aeneas.LimitContract.get_limit env using Result.cases <;>
    simp_all

theorem set_limit_preserves_type (env : EnvState) (value : Std.U32) (typed : LimitTyped env) :
    LimitTyped (HostBridge.runAtomic runSet env value).2 := by
  unfold HostBridge.runAtomic runSet
  cases hCore : storage_contract_aeneas.set_limit_core env value using Result.cases
  · rename_i next
    simpa [Result.match.ok] using set_core_establishes_limit_type env next value hCore
  all_goals simp_all

private def announcementTopics : List RuntimeVal := [.symbol "LIMIT".toUTF8]

theorem publish_announcement_eq_host (env : EnvState) (value : Std.U32) :
    storage_contract_aeneas.publish_announcement env value =
      HostBridge.emitEvent env announcementTopics (.u32 value.bv) := by
  simp [storage_contract_aeneas.publish_announcement, storage_contract_aeneas.LIMIT,
    soroban_sdk_aeneas_shim.Symbol.short, soroban_sdk_aeneas_shim.Env.publish_u32_event,
    announcementTopics]

/-- The extracted core must obtain host authorization before publishing. -/
theorem announcement_requires_authorization (env : EnvState) (author : Address) (value : Std.U32) :
    storage_contract_aeneas.announce_limit_core env author value = (do
      let authed ← HostBridge.requireAuth env author
      storage_contract_aeneas.publish_announcement authed value) := by
  simp [storage_contract_aeneas.announce_limit_core, storage_contract_aeneas.authorize_announcement,
    soroban_sdk_aeneas_shim.Env.require_auth]

def runAnnouncement (env : EnvState) (input : Address × Std.U32) : Result (Unit × EnvState) := do
  let next ← storage_contract_aeneas.announce_limit_core env input.1 input.2
  ok ((), next)

/-- A denied call fails and commits neither state nor events. -/
theorem denied_announcement_rolls_back (env : EnvState) (author : Address) (value : Std.U32)
    (err : Error) (denied : HostBridge.requireAuth env author = fail err) :
    HostBridge.runAtomic runAnnouncement env (author, value) = (fail err, env) := by
  simp [HostBridge.runAtomic, runAnnouncement, announcement_requires_authorization, denied, bind_fail]

/-- A successful call appends exactly one event with the contract, topic and supplied value. -/
theorem announcement_appends_exact_event (env next : EnvState) (author : Address) (value : Std.U32)
    (h : storage_contract_aeneas.announce_limit_core env author value = ok next) :
    next.state.events.toList = env.state.events.toList ++
      [⟨env.ctx.contractId, announcementTopics, .u32 value.bv, false, true⟩] := by
  rw [announcement_requires_authorization] at h
  cases hAuth : HostBridge.requireAuth env author using Result.cases <;> simp [hAuth, bind_ok] at h
  rename_i authed
  obtain ⟨published, hPublished, events⟩ := HostBridge.emitEvent_appends authed announcementTopics (.u32 value.bv)
  rw [publish_announcement_eq_host, hPublished] at h
  simp only [ok.injEq] at h
  subst next
  simpa [(HostBridge.requireAuth_preserves_non_nonce_slots_and_events hAuth).1,
    HostBridge.requireAuth_preserves_ctx hAuth] using events

theorem announcement_preserves_limit_type (env : EnvState) (author : Address) (value : Std.U32)
    (typed : LimitTyped env) : LimitTyped (HostBridge.runAtomic runAnnouncement env (author, value)).2 := by
  simp only [HostBridge.runAtomic, runAnnouncement, announcement_requires_authorization]
  cases hAuth : HostBridge.requireAuth env author using Result.cases <;> simp [bind_ok, typed]
  rename_i authed
  rw [publish_announcement_eq_host]
  obtain ⟨published, hPublished, _⟩ := HostBridge.emitEvent_appends authed announcementTopics (.u32 value.bv)
  simp [hPublished, bind_ok]
  obtain ⟨hCtx, hStore⟩ := HostBridge.emitEvent_preserves_ctx_and_store hPublished
  unfold LimitTyped limitSlotValue at *
  rw [hCtx, hStore, HostBridge.requireAuth_preserves_ctx hAuth]
  rw [Storage.valueAt, HostBridge.requireAuth_preserves_non_temp_slots hAuth _ (by
    change Storage.Durability.persistent ≠ .temporary
    decide)]
  exact typed

inductive LimitCall where
  | get
  | set (value : Std.U32)
  | announce (author : Address) (value : Std.U32)

def runLimitCalls (env : EnvState) : List LimitCall → EnvState
  | [] => env
  | .get :: calls => runLimitCalls (HostBridge.runAtomic runGet env ()).2 calls
  | .set value :: calls => runLimitCalls (HostBridge.runAtomic runSet env value).2 calls
  | .announce author value :: calls => runLimitCalls (HostBridge.runAtomic runAnnouncement env (author, value)).2 calls

/-- Every finite sequence of these modeled atomic endpoints preserves the slot type. -/
theorem limit_type_after_calls (env : EnvState) (calls : List LimitCall) (typed : LimitTyped env) :
    LimitTyped (runLimitCalls env calls) := by
  induction calls generalizing env with
  | nil => exact typed
  | cons call calls ih =>
    cases call with
    | get => exact ih _ (get_limit_preserves_type env typed)
    | set value => exact ih _ (set_limit_preserves_type env value typed)
    | announce author value => exact ih _ (announcement_preserves_limit_type env author value typed)

#assert_module_standard_axioms

end StorageContractProof
