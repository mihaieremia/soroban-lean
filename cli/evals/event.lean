import StorageContractAeneas
import SorobanLean.ProofAudit

open Aeneas Aeneas.Std Result SorobanLeanAeneas SorobanLean.Host

-- An authorized announcement of 42 logs zero in the mutated contract.
theorem mutated_announcement_emits_zero (env authed : EnvState) (author : Address)
    (authorized : HostBridge.requireAuth env author = ok authed) :
    ∃ next, storage_contract_aeneas.announce_limit_core env author 42#u32 = ok next ∧
      next.state.events.toList = env.state.events.toList ++
        [⟨env.ctx.contractId, [.symbol "LIMIT".toUTF8], .u32 0, false, true⟩] := by
  obtain ⟨next, emitted, events⟩ := HostBridge.emitEvent_appends authed [.symbol "LIMIT".toUTF8] (.u32 0)
  refine ⟨next, ?_, ?_⟩
  · simpa [storage_contract_aeneas.announce_limit_core, storage_contract_aeneas.authorize_announcement,
      storage_contract_aeneas.publish_announcement, storage_contract_aeneas.LIMIT,
      soroban_sdk_aeneas_shim.Symbol.short, soroban_sdk_aeneas_shim.Env.require_auth,
      soroban_sdk_aeneas_shim.Env.publish_u32_event, authorized, bind_ok] using emitted
  · simpa [(HostBridge.requireAuth_preserves_non_nonce_slots_and_events authorized).1,
      HostBridge.requireAuth_preserves_ctx authorized] using events

theorem zero_is_not_announced_value : RuntimeVal.u32 0 ≠ RuntimeVal.u32 42 := by
  intro equal
  exact (by decide : (0 : BitVec 32) ≠ 42) (RuntimeVal.u32.inj equal)

#assert_module_standard_axioms
