import StorageContractAeneas
import SorobanLeanAeneas.ConcreteWitness
import SorobanLean.ProofAudit

open Aeneas Aeneas.Std Result SorobanLeanAeneas SorobanLean.Host

-- In a writable footprint, the mutated setter commits zero for a write of 42.
theorem mutated_setter_reads_zero (env : EnvState)
    (writable : ∀ slot, env.ctx.storage.footprint slot = some .readWrite) :
    ∃ next, storage_contract_aeneas.set_limit_core env 42#u32 = ok next ∧
      storage_contract_aeneas.LimitContract.get_limit next = ok (some 0#u32) := by
  have existsWrite : ∃ next,
      HostBridge.storageSet env .persistent StorageContractModel.limitCodec () 0#u32 = ok next :=
    ⟨_, (ConcreteWitness.storageSet_ok env .persistent StorageContractModel.limitCodec () 0#u32 writable).1⟩
  obtain ⟨next, written⟩ := existsWrite
  refine ⟨next, ?_, ?_⟩
  · simpa [storage_contract_aeneas.set_limit_core, storage_contract_aeneas.write_limit,
      storage_contract_aeneas.LIMIT, soroban_sdk_aeneas_shim.Symbol.short,
      soroban_sdk_aeneas_shim.Env.storage_persistent_set, bind_ok] using written
  · simpa [storage_contract_aeneas.LimitContract.get_limit, storage_contract_aeneas.get_limit_core,
      storage_contract_aeneas.read_limit, storage_contract_aeneas.LIMIT,
      soroban_sdk_aeneas_shim.Symbol.short, soroban_sdk_aeneas_shim.Env.storage_persistent_get] using
      HostBridge.storageGet_after_set written (StorageContractModel.limitCodec_roundtrip 0#u32)

theorem zero_is_not_requested_value : (0#u32 : U32) ≠ 42#u32 := by decide

#assert_module_standard_axioms
