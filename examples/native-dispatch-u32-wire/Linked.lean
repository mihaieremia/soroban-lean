import NativeDispatchU32.Bridge
import NativeValAbi.Bridge
import SorobanLean.ProofAudit

namespace NativeDispatchU32.Linked

open Aeneas.Std
open NativeDispatchU32.Bridge
open SorobanLean.Host

/-- Both extraction packages describe the pinned EnvBase default. For x/2 the
    checker verifies that Host inherits this method. The ABI proof discharges
    structural validation and rules out the object branch for the U32 word. -/
theorem x2_return_uses_native_integrity {Env : Type}
    (dispatchEnv : Code.soroban_env_common.env.Env Env Code.host.error.HostError)
    (nativeEnv : NativeValAbi.Code.env.EnvBase Env Code.host.error.HostError)
    (env : Env) (host : Code.host.Host) (bits : BitVec 32)
    (binding : dispatchEnv.EnvBaseInst.check_val_integrity env (canonicalU32 bits) =
      NativeValAbi.Code.env.EnvBase.check_val_integrity.default nativeEnv env (canonicalU32 bits)) :
    Code.vm.dispatch.proof_dispatch_u32_wire dispatchEnv (canonicalU32 bits) env host =
      .ok (.Ok (signedWire (canonicalU32 bits))) ∧
    (signedWire (canonicalU32 bits)).bv = Value.fromU32 bits := by
  have checked : NativeValAbi.Code.env.EnvBase.check_val_integrity.default
      nativeEnv env (canonicalU32 bits) = .ok (.Ok ()) := by
    have tag : Value.rawTag (canonicalU32 bits).bv = Value.Tag.u32Val := by
      change Value.rawTag (Value.fromU32 bits) = Value.Tag.u32Val
      simp only [Value.fromU32, Value.rawTag_packFields]
    have minorField : Value.minor (canonicalU32 bits).bv = 0 := by
      change Value.minor (Value.fromU32 bits) = 0
      simp only [Value.fromU32, Value.minor_packFields]
    have valid : ValueIntegrity.isGood (canonicalU32 bits).bv = true := by
      unfold ValueIntegrity.isGood
      rw [tag, minorField]
      rfl
    have nonObject : (Value.rawTag (canonicalU32 bits).bv).isObject = false := by
      rw [tag]
      rfl
    rw [NativeValAbi.Bridge.default_integrity_matches, valid, nonObject]
    rfl
  have localDefault := canonical_default_integrity dispatchEnv.EnvBaseInst env bits
  exact ⟨canonical_return_matches dispatchEnv env host bits (binding.trans (checked.trans localDefault.symm)), rfl⟩

end NativeDispatchU32.Linked

#audit_soroban_theorem NativeDispatchU32.Linked.x2_return_uses_native_integrity
