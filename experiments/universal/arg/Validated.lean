import Specialized

namespace Validation
open Aeneas Aeneas.Std SorobanLean.Host.Value

theorem format (x : BitVec 32) :
    srbl_abi.soroban_env_common.val.Val.is_good ⟨fromU32 x⟩ = .ok true := by
  have good := Adm.correct ⟨fromU32 x⟩
  rw [srbl_abi.good, srbl_abi.soroban_env_common.val.Val.from_payload, bind_ok,
    Adm.format] at good
  change _ = Result.ok (Adm.expected (fromU32 x) (rawTag (fromU32 x)).toNat) at good
  rw [fromU32, rawTag_packFields] at good
  change _ = Result.ok (decide (minor (packFields x 0 .u32Val) = 0)) at good
  rw [minor_packFields, decide_eq_true rfl] at good
  exact good

theorem accepted {H E : Type} (ops : Operations H E) (host : H) (x : BitVec 32) :
    integrity ops host ⟨fromU32 x⟩ = .ok (.Ok ()) := by
  rw [integrity, format, bind_ok, ite_eq_left rfl, ObjectCodec.try_from, bind_ok]
  rw [show U64.bv ⟨fromU32 x⟩ = fromU32 x by rfl, fromU32, rawTag_packFields]
  rfl

theorem validated {H E : Type} (ops : Operations H E) (host : H) (x : BitVec 32) :
    validate ops ⟨fromU32 x⟩ host = .ok (.Ok ⟨fromU32 x⟩) := by
  simp only [validate, copyVal, toVal, bind_ok, accepted, core.result.Result.Insts.CoreOpsTry.branch]

end Validation
#assert_module_standard_axioms
#emit_soroban_theorem_type Validation.format
#emit_soroban_theorem_type Validation.accepted
#emit_soroban_theorem_type Validation.validated
