import StorageContractAeneas
import SorobanLean.ProofAudit

open Aeneas Aeneas.Std Result SorobanLeanAeneas SorobanLean.Host

-- The modeled host denies this source account, while the mutated test endpoint succeeds.
theorem mutated_announcement_succeeds_after_denial (env : EnvState) (author : SourceAccountAuth.Account)
    (noSigned : env.state.signedAuthorization = none) (active : env.state.auth.frames ≠ [])
    (wrong : author ≠ env.state.auth.source) :
    HostBridge.requireAuth env (.account author) = fail .panic ∧
      storage_contract_aeneas.LimitContract.announce_limit env (.account author) 42#u32 = ok () := by
  refine ⟨HostBridge.requireAuth_source_wrong_account noSigned active wrong, ?_⟩
  simp [storage_contract_aeneas.LimitContract.announce_limit, storage_contract_aeneas.announce_limit_core,
    storage_contract_aeneas.publish_announcement, storage_contract_aeneas.LIMIT,
    soroban_sdk_aeneas_shim.Symbol.short, soroban_sdk_aeneas_shim.Env.publish_u32_event,
    HostBridge.emitEvent, bind_ok]

#assert_module_standard_axioms
