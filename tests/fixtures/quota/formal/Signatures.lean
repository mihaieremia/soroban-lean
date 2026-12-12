import ContractAeneas
import SorobanLean.ProofAudit
open Aeneas Aeneas.Std Result

def QuotaLaw.stable : Prop :=
  ∀ (env : soroban_sdk_aeneas_shim.Env) (demand limit : Std.U32),
    quota_policy_srbl_audit.Quota.allowed env demand limit ⦃ r =>
      r.val ≤ limit.val ∧ quota_policy_srbl_audit.Quota.allowed env r limit = ok r ⦄
