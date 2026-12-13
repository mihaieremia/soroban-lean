import SorobanLean.SDK.Invocation

/-!
The shared update helpers in soroban-sdk 30.0.0, src/storage.rs:213–257.
Persistent, Temporary and Instance all delegate to these helpers in native
and Wasm builds. The closure can capture Env. Its ledger effects precede
the final write, even if it writes the same key. An ordinary Result::Err
returns control to the caller, which can still decide to abort the frame.

The projection uses admitted keys and typed codecs on the decoded ledger.
Callback execution, footprint, TTL context and authorization are inputs.
Gas, Rust ownership and compilation are outside this model.
-/
namespace SorobanLean.SDK.EffectfulStorage

open SorobanLean.Host SorobanLean.Host.LedgerState
open SorobanLean.SDK.StorageCodecs SorobanLean.SDK.Invocation

variable {κ ν ε : Type}

/-- An outer error is a host failure. The inner error is the closure's return value. -/
def tryUpdate (ctx : Context) (d : Host.Storage.Durability)
    (kc : KeyCodec κ) (vc : ValCodec ν) (key : κ)
    (callback : Option ν → Action (Except ε ν)) : Action (Except ε ν) :=
  fun before =>
    match ledgerGet ctx before d kc vc key with
    | .error e => (.error e, before)
    | .ok old =>
      match (callback old).run before with
      | (.error e, after) => (.error e, after)
      | (.ok (.error e), after) => (.ok (.error e), after)
      | (.ok (.ok value), after) =>
        match putContractData ctx after d (kc.encode key) (vc.encode value) with
        | .error e => (.error e, after)
        | .ok next => (.ok (.ok value), next)

/-- The infallible closure in update can still encounter a host failure. -/
def update (ctx : Context) (d : Host.Storage.Durability)
    (kc : KeyCodec κ) (vc : ValCodec ν) (key : κ)
    (callback : Option ν → Action ν) : Action ν :=
  fun before =>
    let lift : Option ν → Action (Except Empty ν) := fun old s =>
      let (out, t) := (callback old).run s
      (out.map Except.ok, t)
    let (out, t) := (tryUpdate ctx d kc vc key lift).run before
    (out.map (fun | .ok v => v | .error e => nomatch e), t)

variable {ctx : Context} {d : Host.Storage.Durability}
    {kc : KeyCodec κ} {vc : ValCodec ν} {key : κ}
    {cb : Option ν → Action (Except ε ν)}
    {before after next : State} {old : Option ν} {v : ν} {e : HostError}

theorem read_failure (cb : Option ν → Action (Except ε ν))
    (read : ledgerGet ctx before d kc vc key = .error e) :
    (tryUpdate ctx d kc vc key cb).run before = (.error e, before) := by
  simp only [ExceptT.run, tryUpdate, read]

theorem callback_failure (read : ledgerGet ctx before d kc vc key = .ok old)
    (run : (cb old).run before = (.error e, after)) :
    (tryUpdate ctx d kc vc key cb).run before = (.error e, after) := by
  unfold ExceptT.run at run
  simp only [ExceptT.run, tryUpdate, read, run]

theorem callback_rejected {reason : ε}
    (read : ledgerGet ctx before d kc vc key = .ok old)
    (run : (cb old).run before = (.ok (.error reason), after)) :
    runTx (tryUpdate ctx d kc vc key cb) before = (.ok (.error reason), after) := by
  unfold ExceptT.run at run
  simp only [runTx, ExceptT.run, tryUpdate, read, run]

theorem write_failure (read : ledgerGet ctx before d kc vc key = .ok old)
    (run : (cb old).run before = (.ok (.ok v), after))
    (failed : putContractData ctx after d (kc.encode key) (vc.encode v) = .error e) :
    (tryUpdate ctx d kc vc key cb).run before = (.error e, after) := by
  unfold ExceptT.run at run
  simp only [ExceptT.run, tryUpdate, read, run, failed]

theorem host_failure_rollback
    (failed : (tryUpdate ctx d kc vc key cb).run before = (.error e, after))
    (appended : after.events = ⟨before.events.toList ++ tail⟩) :
    ∃ restored, runTx (tryUpdate ctx d kc vc key cb) before = (.error e, restored) ∧
      Rollback before restored := by
  refine ⟨_, ?_, rollback_of_append before after tail appended⟩
  rw [runTx, failed]

theorem success_iff :
    (tryUpdate ctx d kc vc key cb).run before = (.ok (.ok v), next) ↔
      ∃ old after, ledgerGet ctx before d kc vc key = .ok old ∧
        (cb old).run before = (.ok (.ok v), after) ∧
        putContractData ctx after d (kc.encode key) (vc.encode v) = .ok next := by
  constructor
  · intro h
    unfold ExceptT.run tryUpdate at h
    split at h
    · cases h
    next old read =>
      split at h
      · cases h
      · cases h
      next value after run =>
        split at h
        · cases h
        next out written =>
          cases h
          exact ⟨old, after, read, run, written⟩
  · rintro ⟨old, after, read, run, written⟩
    unfold ExceptT.run at run
    simp only [ExceptT.run, tryUpdate, read, run, written]

theorem update_execution (f : Option ν → Action ν) :
    (update ctx d kc vc key f).run before =
      match ledgerGet ctx before d kc vc key with
      | .error err => (.error err, before)
      | .ok previous =>
        match (f previous).run before with
        | (.error err, t) => (.error err, t)
        | (.ok value, t) =>
          match putContractData ctx t d (kc.encode key) (vc.encode value) with
          | .error err => (.error err, t)
          | .ok u => (.ok value, u) := by
  simp only [ExceptT.run, update, tryUpdate]
  cases ledgerGet ctx before d kc vc key with
  | error => rfl
  | ok previous =>
    simp only
    obtain ⟨res, t⟩ := (f previous) before
    cases res with
    | error => rfl
    | ok value =>
      simp only [Except.map]
      cases putContractData ctx t d (kc.encode key) (vc.encode value) <;> rfl

/-- The SDK's final write replaces any same-key callback write. It preserves
the callback's deadline at that slot and all its changes to other slots.
The reference table is reconciled against the resulting store. -/
theorem stored_value (written : putContractData ctx after d (kc.encode key) (vc.encode v) = .ok next) :
    let slot := ctx.storage.slot d (kc.encode key)
    ledgerGet ctx next d kc vc key = .ok (some v) ∧
    Host.Storage.ttlAt next.store slot =
      (after.store slot).elim (ctx.storage.ttlForNewEntry d) Host.Storage.Entry.liveUntilLedger ∧
    (∀ other, other ≠ slot → next.store other = after.store other) ∧
    next = {after with store := next.store, contractTtl := projectReferences next.store after.contractTtl} := by
  obtain ⟨store, raw, h⟩ := successfulBind written
  cases h
  have saved := mapError_eq_ok raw
  obtain ⟨_, _, put⟩ := successfulBind saved
  have ok := mapError_eq_ok put
  have effect := Host.Storage.put_contract_data_effect ctx.storage after.store store d
    (kc.encode key) (vc.encode v) ok
  have read := get_after_set_same ctx.storage after.store store d kc vc key v ok
  refine ⟨?_, effect.2.1, effect.2.2, rfl⟩
  simp [ledgerGet, read, Except.mapError]

theorem try_update_readback (ok : (tryUpdate ctx d kc vc key cb).run before = (.ok (.ok v), next)) :
    ledgerGet ctx next d kc vc key = .ok (some v) := by
  obtain ⟨_, _, _, _, written⟩ := success_iff.mp ok
  exact (stored_value (kc := kc) (vc := vc) written).1

theorem update_readback {f : Option ν → Action ν}
    (ok : (update ctx d kc vc key f).run before = (.ok v, next)) :
    ledgerGet ctx next d kc vc key = .ok (some v) := by
  rw [update_execution] at ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  next out written =>
    cases ok
    exact (stored_value (kc := kc) (vc := vc) written).1

/-- A second update to the same slot must start with the first return value,
even if either callback did additional work. -/
theorem consecutive_updates {χ : Type} {second : Option ν → Action (Except χ ν)}
    {middle : State} {firstValue : ν}
    (first : (tryUpdate ctx d kc vc key cb).run before = (.ok (.ok firstValue), middle)) :
    (tryUpdate ctx d kc vc key second).run middle = (.ok (.ok v), next) ↔
      ∃ after, (second (some firstValue)).run middle = (.ok (.ok v), after) ∧
        putContractData ctx after d (kc.encode key) (vc.encode v) = .ok next := by
  rw [success_iff]
  simp only [try_update_readback first, Except.ok.injEq]
  constructor
  · rintro ⟨prior, t, same, run, put⟩
    subst prior
    exact ⟨t, run, put⟩
  · rintro ⟨t, run, put⟩
    exact ⟨some firstValue, t, rfl, run, put⟩

/-- The SDK does not undo a callback's independent storage effects. The
    disjointness condition compares encoded slots and allows different
    key codecs, contract namespaces and storage classes. -/
theorem other_slot_readback {κ' ν' : Type} (otherCtx : Context)
    (otherD : Host.Storage.Durability) (otherK : KeyCodec κ') (otherV : ValCodec ν')
    (otherKey : κ')
    (distinct : otherCtx.storage.slot otherD (otherK.encode otherKey) ≠
      ctx.storage.slot d (kc.encode key))
    (ok : (tryUpdate ctx d kc vc key cb).run before = (.ok (.ok v), next)) :
    ∃ prior after, ledgerGet ctx before d kc vc key = .ok prior ∧
      (cb prior).run before = (.ok (.ok v), after) ∧
      ledgerGet otherCtx next otherD otherK otherV otherKey =
        ledgerGet otherCtx after otherD otherK otherV otherKey := by
  obtain ⟨prior, t, read, run, written⟩ := success_iff.mp ok
  exact ⟨prior, t, read, run, ledgerGet_congr_slot _ _ _ _ _ _ _
    ((stored_value (kc := kc) (vc := vc) written).2.2.1 _ distinct)⟩

end SorobanLean.SDK.EffectfulStorage
#assert_module_standard_axioms
