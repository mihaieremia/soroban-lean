import StorageContractProof

open Aeneas Aeneas.Std Result
open SorobanLean.Host SorobanLeanAeneas
open storage_contract_aeneas StorageContractProof

namespace StorageEffects

private theorem failure {α : Type} (i : RustEffect.Input)
    (k : RustEffect.Output i → Result α) : fail i.1 = vis i k := by
  cases i
  rw [Result.fail_eq_vis]
  congr 1
  funext impossible
  cases impossible

/-- All outcomes of the public read leave the modeled environment unchanged. -/
theorem read_only (env : EnvState) :
    HostBridge.runAtomic runGet env () = (LimitContract.get_limit env, env) := by
  unfold HostBridge.runAtomic runGet
  cases LimitContract.get_limit env using Result.cases <;> simp
  exact failure _ _

/-- The public wrapper discards the next environment. It returns exactly the
    status of the modeled atomic call, even on failure. -/
theorem set_result (env : EnvState) (value : Std.U32) :
    (HostBridge.runAtomic runSet env value).1 = LimitContract.set_limit env value := by
  unfold HostBridge.runAtomic runSet LimitContract.set_limit
  cases set_limit_core env value using Result.cases <;> simp
  exact failure _ _

theorem announcement_result (env : EnvState) (author : Address) (value : Std.U32) :
    (HostBridge.runAtomic runAnnouncement env (author, value)).1 =
      LimitContract.announce_limit env author value := by
  unfold HostBridge.runAtomic runAnnouncement LimitContract.announce_limit
  cases announce_limit_core env author value using Result.cases <;> simp
  exact failure _ _

/-- A new entry uses the host minimum. Updating an existing entry preserves
    its lifetime. There is no intervening expiry or separate TTL extension. -/
theorem set_ttl (env next : EnvState) (value : Std.U32)
    (wrote : set_limit_core env value = ok next) :
    let slot := env.ctx.storage.slot .persistent (.symbol "LIMIT".toUTF8)
    Storage.ttlAt next.state.store slot =
      (env.state.store slot).elim (some env.ctx.storage.persistentMinLiveUntil)
        Storage.Entry.liveUntilLedger := by
  rw [set_core_eq_host] at wrote
  obtain ⟨_, put, rfl⟩ := HostBridge.liftStorageError_env_ok wrote
  exact (Storage.put_contract_data_effect _ _ _ _ _ _ put).2.1

/-- State and emitted event both refer to the committed transaction. -/
theorem committed_announcement (env next : EnvState) (author : Address) (value : Std.U32)
    (published : announce_limit_core env author value = ok next) :
    HostBridge.runAtomic runAnnouncement env (author, value) = (ok (), next) ∧
    next.state.events.toList = env.state.events.toList ++
      [⟨env.ctx.contractId, [.symbol "LIMIT".toUTF8], .u32 value.bv, false, true⟩] := by
  refine ⟨HostBridge.runAtomic_ok ?_, announcement_appends_exact_event env next author value published⟩
  simp [runAnnouncement, published]

/-- Restate the transition order and raw observation independently of the
    names in the v1 signature. The initial hypothesis concerns the same key. -/
def step (env : EnvState) : LimitCall → EnvState
  | .get => (HostBridge.runAtomic runGet env ()).2
  | .set v => (HostBridge.runAtomic runSet env v).2
  | .announce who v => (HostBridge.runAtomic runAnnouncement env (who, v)).2

def raw (env : EnvState) : Option RuntimeVal :=
  Storage.valueAt env.state.store (env.ctx.storage.slot .persistent (.symbol "LIMIT".toUTF8))

theorem deployed_calls (env : EnvState) (calls : List LimitCall) (initial : raw env = none) :
    raw (calls.foldl step env) = none ∨
      ∃ bits : BitVec 32, raw (calls.foldl step env) = some (.u32 bits) := by
  have order (start : EnvState) (xs : List LimitCall) :
      xs.foldl step start = runLimitCalls start xs := by
    induction xs generalizing start with
    | nil => rfl
    | cons call rest ih =>
      cases call <;> simp only [List.foldl_cons, step, runLimitCalls, ih]
  rw [order]
  exact limit_type_after_calls env calls (empty_limit_is_typed env initial)

/-- A concrete writable, empty environment witnesses actual core success and
    the public return values in the same context. -/
theorem successful_write :
    ∃ env next : EnvState, limitSlotValue env = none ∧
      LimitContract.set_limit env 17#u32 = ok () ∧
      HostBridge.runAtomic runSet env 17#u32 = (ok (), next) ∧
      LimitContract.get_limit next = ok (some 17#u32) := by
  let env : EnvState := {
    ctx := { storage := ⟨1#256, fun _ => some .readWrite, 0, 100⟩, source := 2#256 }
    state := {
      store := fun _ => none
      events := #[]
      contractTtl := fun _ => none
      auth := SourceAccountAuth.State.start 2#256 ⟨1#256, "set_limit", []⟩ [] } }
  obtain ⟨next, wrote⟩ := set_core_can_succeed env 17#u32 (fun _ => rfl)
  exact ⟨env, next, rfl, public_set_succeeds_of_core env next _ wrote,
    atomic_set_commits_and_next_reads env next _ wrote⟩

#assert_module_standard_axioms

end StorageEffects
