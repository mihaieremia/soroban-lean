import General
import SorobanLean.ProofAudit
import SorobanLean.Host.GuestAbi

namespace Failure
open Aeneas Aeneas.Std srbl_failure SorobanLean.Host
open soroban_env_host.host.error soroban_env_common.val

variable {H D T : Type}

/-- Native error packing in the pinned guest ABI. -/
theorem context_word : context_internal = .ok 30064771587#u64 := by
  simp only [context_internal, soroban_env_common.error.Error.from_type_and_code,
    soroban_env_common.error.Error.from_major_minor, soroban_env_common.error.Error.to_val,
    Val.from_major_minor_and_tag, Val.from_body_and_tag, Val.get_payload, TAG_BITS, MINOR_BITS,
    lift, bind_ok, HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft,
    UScalar.ofNatCore_val_eq, UScalarTy.U64_numBits_eq, Nat.reduceLT, ite_true]
  rfl

theorem context_decode :
    GuestAbi.immediate 30064771587 = .ok (.error ⟨2, 7⟩) := by
  rfl

theorem no_debug_info (host : H) :
    Host.maybe_get_debug_info (D := D) host = .ok none := by
  rfl

theorem from_error (error : U64) :
    make_error (D := D) error = .ok ⟨error, none⟩ := by
  simp only [make_error, HostError.Insts.CoreConvertFrom.from, core.convert.IntoFrom.into,
    bind_ok]
  rfl

theorem augment_identity (host : H) (result : core.result.Result T (HostError D)) :
    augment host result = .ok result := by
  cases result with
  | Ok _ => rfl
  | Err err =>
    rcases err with ⟨_,_ | _⟩ <;>
      simp [augment, soroban_env_host.host.Host.Insts.Soroban_env_commonEnvEnvBaseHostError.augment_err_result,
        core.option.Option.is_none, no_debug_info]
end Failure
#assert_module_standard_axioms
#emit_soroban_theorem_type Failure.context_word
#emit_soroban_theorem_type Failure.context_decode
#emit_soroban_theorem_type Failure.no_debug_info
#emit_soroban_theorem_type Failure.from_error
#emit_soroban_theorem_type Failure.augment_identity
