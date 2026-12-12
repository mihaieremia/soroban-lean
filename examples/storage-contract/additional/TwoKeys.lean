import StorageContractAeneas
import SorobanLean.SDK.StorageCodecs
import SorobanLeanAeneas.ConcreteWitness
import SorobanLean.ProofAudit

/-! A two-key HostBridge model. Only LIMIT belongs to the extracted contract.
    Enabled is an additional modeled key with a different value type. -/

open Aeneas Aeneas.Std Result
open SorobanLean SorobanLean.Host SorobanLeanAeneas

namespace TwoKeys

/-- A write leaves any read at a distinct encoded key unchanged, including a
    missing value or a decoding error. The two codecs can use different types. -/
theorem read_after_other_write {K V E K' V' E' : Type} {before after : EnvState}
    {write : SDK.Storage.Codec K RuntimeVal V RuntimeVal E} {k : K} {v : V}
    (read : SDK.Storage.Codec K' RuntimeVal V' RuntimeVal E') (other : K')
    (distinct : read.encodeKey other ≠ write.encodeKey k)
    (wrote : HostBridge.storageSet before .persistent write k v = ok after) :
    HostBridge.storageGet after .persistent read other =
      HostBridge.storageGet before .persistent read other := by
  apply HostBridge.storageGet_congr_slot
  · rw [HostBridge.storageSet_preserves_ctx wrote]
  · apply HostBridge.storageSet_preserves_other_slots wrote
    exact fun equal => distinct (congrArg Storage.Slot.key equal)

open StorageContractModel SDK.StorageCodecs

def enabledCodec := toStorageCodec (KeyCodec.unitTag "Enabled") ValCodec.bool

theorem distinct_keys : limitCodec.encodeKey () ≠ enabledCodec.encodeKey () := by
  intro h
  cases h

def writePair (env : EnvState) (input : Std.U32 × Bool) : Result (Unit × EnvState) := do
  let middle ← HostBridge.storageSet env .persistent limitCodec () input.1
  let final ← HostBridge.storageSet middle .persistent enabledCodec () input.2
  ok ((), final)

/-- A second write failure rolls back the first write in the same transaction. -/
theorem second_failure (env middle : EnvState) (limit : Std.U32) (enabled : Bool) (err : Error)
    (first : HostBridge.storageSet env .persistent limitCodec () limit = ok middle)
    (second : HostBridge.storageSet middle .persistent enabledCodec () enabled = fail err) :
    HostBridge.runAtomic writePair env (limit, enabled) = (fail err, env) := by
  apply HostBridge.runAtomic_fail_rolls_back
  simp [writePair, first, second]

/-- Executable writes exist from every fully writable footprint. The first
    value remains readable even after the second write. -/
theorem two_writes (env : EnvState) (limit : Std.U32) (enabled : Bool)
    (writable : ∀ slot, env.ctx.storage.footprint slot = some .readWrite) :
    ∃ final : EnvState,
      HostBridge.runAtomic writePair env (limit, enabled) = (ok (), final) ∧
      HostBridge.storageGet final .persistent limitCodec () = ok (some limit) ∧
      HostBridge.storageGet final .persistent enabledCodec () = ok (some enabled) := by
  have first := (ConcreteWitness.storageSet_ok env .persistent limitCodec () limit writable).1
  have second := (ConcreteWitness.storageSet_ok _ .persistent enabledCodec () enabled
    (by rw [HostBridge.storageSet_preserves_ctx first]; exact writable)).1
  refine ⟨_, ?_, ?_, HostBridge.storageGet_after_set second (ValCodec.bool.roundtrip _)⟩
  · apply HostBridge.runAtomic_ok
    simp [writePair, first, second]
  rw [read_after_other_write limitCodec () distinct_keys second]
  exact HostBridge.storageGet_after_set first (limitCodec_roundtrip _)

private def emptyEnv (footprint : Storage.Slot Auth.ContractId RuntimeVal → Option Storage.Access) :
    EnvState := {
    ctx := { storage := ⟨1#256, footprint, 0, 0⟩, source := 2#256 }
    state := {
      store := fun _ => none
      events := #[]
      contractTtl := fun _ => none
      auth := SourceAccountAuth.State.start 2#256 ⟨1#256, "write_pair", []⟩ [] } }

/-- A concrete empty store meets the premise of the general success theorem. -/
theorem success_witness :
    ∃ env final : EnvState,
      env.state.store = (fun _ => none) ∧
      HostBridge.runAtomic writePair env (17#u32, true) = (ok (), final) ∧
      HostBridge.storageGet final .persistent limitCodec () = ok (some 17#u32) ∧
      HostBridge.storageGet final .persistent enabledCodec () = ok (some true) := by
  let env := emptyEnv (fun _ => some .readWrite)
  obtain ⟨final, success⟩ := two_writes env 17#u32 true (fun _ => rfl)
  exact ⟨env, final, rfl, success⟩

/-- A footprint admitting only symbol keys permits LIMIT but excludes Enabled. -/
theorem rollback_witness :
    ∃ env middle : EnvState,
      HostBridge.storageSet env .persistent limitCodec () 17#u32 = ok middle ∧
      HostBridge.storageSet middle .persistent enabledCodec () true = fail .panic ∧
      HostBridge.runAtomic writePair env (17#u32, true) = (fail .panic, env) := by
  let env := emptyEnv fun slot => match slot.key with
    | .symbol _ => some .readWrite
    | _ => none
  exact ⟨env, _, rfl, rfl, second_failure env _ 17#u32 true .panic rfl rfl⟩

#assert_module_standard_axioms
end TwoKeys
