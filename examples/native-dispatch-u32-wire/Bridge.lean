import NativeDispatchU32.Code.Funs
import SorobanLean.Host.ValueIntegrity

namespace NativeDispatchU32.Bridge

open Aeneas Aeneas.Std
open NativeDispatchU32.Code
open SorobanLean.Host.Value

def canonicalU32 (bits : BitVec 32) : U64 := ⟨fromU32 bits⟩

def signedWire (word : U64) : I64 := ⟨word.bv⟩

private theorem canonical_tag (bits : BitVec 32) :
    (fromU32 bits).extractLsb' 0 8 = 4 := by
  change rawTag (fromU32 bits) = 4
  simp [fromU32, Tag.u32Val]

private theorem canonical_minor (bits : BitVec 32) :
    (fromU32 bits).extractLsb' 8 24 = 0 := by
  rw [fromU32, packFields, pack, BitVec.extractLsb'_append_eq_of_le (by decide)]
  exact BitVec.extractLsb'_append_eq_right

theorem canonical_validity_projection (bits : BitVec 32) :
    soroban_env_common.val.Val.is_good (canonicalU32 bits) = .ok true := by
  have tag : (canonicalU32 bits).bv.extractLsb' 0 8 = 4 := canonical_tag bits
  have minorField : (canonicalU32 bits).bv.extractLsb' 8 24 = 0 := canonical_minor bits
  unfold soroban_env_common.val.Val.is_good
  rw [tag, minorField]
  rfl

theorem validate_passes_original_value {Env Err : Type}
    (inst : Code.soroban_env_common.env.Env Env Err) (env : Env) (value : U64)
    (accepted : inst.EnvBaseInst.check_val_integrity env value = .ok (.Ok ())) :
    Code.vm.dispatch.proof_dispatch_validate_u32 inst value env = .ok (.Ok value) := by
  unfold Code.vm.dispatch.proof_dispatch_validate_u32
    Code.soroban_env_common.num.U32Val.Insts.Soroban_env_commonEnvCheckedEnvArg.check_env_arg
  rw [Code.soroban_env_common.num.U32Val.Insts.CoreCloneClone.clone, bind_ok]
  rw [Code.soroban_env_common.val.Val.Insts.CoreConvertFromU32Val.from, bind_ok]
  rw [accepted, bind_ok]
  rw [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]

/-- On a canonical U32 the extracted default returns before calling either
    environment callback. This holds for arbitrary implementations of both. -/
theorem canonical_default_integrity {Env Err : Type}
    (inst : Code.soroban_env_common.env.EnvBase Env Err) (env : Env) (bits : BitVec 32) :
    Code.soroban_env_common.env.EnvBase.check_val_integrity.default inst env (canonicalU32 bits) =
      .ok (.Ok ()) := by
  have nonObject :
      soroban_env_common.object.Object.Insts.CoreConvertTryFromValConversionError.try_from
        (canonicalU32 bits) = .ok (.Err ()) := by
    have tag : (canonicalU32 bits).bv.extractLsb' 0 8 = 4 := canonical_tag bits
    simp only [soroban_env_common.object.Object.Insts.CoreConvertTryFromValConversionError.try_from, tag]
    rfl
  unfold Code.soroban_env_common.env.EnvBase.check_val_integrity.default
  change Aeneas.Std.bind (soroban_env_common.val.Val.is_good (canonicalU32 bits)) _ = _
  rw [canonical_validity_projection, bind_ok]
  change Aeneas.Std.bind
    (soroban_env_common.object.Object.Insts.CoreConvertTryFromValConversionError.try_from
      (canonicalU32 bits)) _ = _
  rw [nonObject, bind_ok]

theorem relative_marshal_preserves_bits (host : Code.host.Host) (value : U64) :
    Code.vm.dispatch.proof_dispatch_marshal_u32 value host = .ok (.Ok (.I64 (signedWire value))) := by
  have signedCast : UScalar.hcast .I64 value = signedWire value := by
    simp [UScalar.hcast, signedWire, BitVec.zeroExtend, BitVec.setWidth_eq]
  simp [Code.vm.dispatch.proof_dispatch_marshal_u32,
    Code.vm.dispatch.RelativeObjectConversion.marshal_relative_from_self.default,
    Code.vm.dispatch.RelativeObjectConversion.absolute_to_relative.default,
    Code.soroban_env_common.num.U32Val.Insts.Soroban_env_commonValWasmiMarshal.marshal_from_self,
    Code.soroban_env_common.val.Val.Insts.Soroban_env_commonValWasmiMarshal.marshal_from_self,
    Code.soroban_env_common.num.U32Val.to_val, Code.soroban_env_common.val.Val.get_payload,
    core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift, signedCast]

theorem canonical_return_matches {Env : Type}
    (inst : Code.soroban_env_common.env.Env Env Code.host.error.HostError)
    (env : Env) (host : Code.host.Host) (bits : BitVec 32)
    (binding : inst.EnvBaseInst.check_val_integrity env (canonicalU32 bits) =
      Code.soroban_env_common.env.EnvBase.check_val_integrity.default inst.EnvBaseInst env (canonicalU32 bits)) :
    Code.vm.dispatch.proof_dispatch_u32_wire inst (canonicalU32 bits) env host =
      .ok (.Ok (signedWire (canonicalU32 bits))) := by
  have validation := validate_passes_original_value inst env (canonicalU32 bits)
    (binding.trans (canonical_default_integrity inst.EnvBaseInst env bits))
  have marshalling := relative_marshal_preserves_bits host (canonicalU32 bits)
  unfold Code.vm.dispatch.proof_dispatch_validate_u32 at validation
  unfold Code.vm.dispatch.proof_dispatch_marshal_u32 at marshalling
  simp only [Code.vm.dispatch.proof_dispatch_u32_wire, validation, marshalling,
    core.result.Result.map_err_ok, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]

end NativeDispatchU32.Bridge
