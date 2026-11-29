import NativeContractCall.Code.Funs
import SorobanLean.Host.GuestCall
import SorobanLean.ProofAudit

namespace NativeContractCall

open Aeneas Aeneas.Std Result
open SorobanLean.Host
open SorobanLean.Wasm (Trap)
open Code

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

private abbrev ErrorWord := soroban_env_common.error.Error

private def rawKind (wire : ErrorWord) : UInt32 :=
  UInt32.ofBitVec ((Value.minor wire.bv).setWidth 32)

private def rawCode (wire : ErrorWord) : UInt32 :=
  UInt32.ofBitVec (Value.major wire.bv)

private def asTrap (wire : ErrorWord) : Trap := .hostError (rawKind wire) (rawCode wire)

private theorem shr_tag (wire : Std.U64) :
    (wire >>> (8#usize : Std.Usize)) = .ok ⟨wire.bv >>> 8⟩ := rfl

private theorem shr_minor (wire : Std.U64) :
    (wire >>> (24#usize : Std.Usize)) = .ok ⟨wire.bv >>> 24⟩ := rfl

private theorem u32_eq (a b : Std.U32) : a = b ↔ a.bv = b.bv := by
  cases a
  cases b
  simp

/- The predicates inspect the same major and minor fields as GuestError. -/
private theorem get_minor (wire : ErrorWord) :
    soroban_env_common.val.Val.get_minor wire =
      .ok (⟨(Value.minor wire.bv).setWidth 32⟩ : Std.U32) := by
  simp only [soroban_env_common.val.Val.get_minor,
    soroban_env_common.val.Val.get_body, soroban_env_common.val.TAG_BITS,
    soroban_env_common.val.MINOR_MASK, bind_ok, lift, shr_tag]
  simp only [Result.ok.injEq, u32_eq, UScalar.cast_bv_eq]
  change (((wire.bv >>> 8) &&& 16777215#64).setWidth 32) =
    (Value.minor wire.bv).setWidth 32
  unfold Value.minor Value.body
  apply BitVec.eq_of_getElem_eq
  intro index bound
  simp
  have mask : (16777215#32)[index] = decide (index < 24) := by
    change (16777215#32).getLsbD index = _
    rw [BitVec.getLsbD_ofNat]
    simp only [bound, decide_true, Bool.true_and]
    exact Nat.testBit_two_pow_sub_one 24 index
  rw [mask]
  have withinBody : index < 56 := by omega
  simp [withinBody, Bool.and_comm]

private theorem get_major (wire : ErrorWord) :
    soroban_env_common.val.Val.get_major wire =
      .ok (⟨Value.major wire.bv⟩ : Std.U32) := by
  simp only [soroban_env_common.val.Val.get_major,
    soroban_env_common.val.Val.get_body, soroban_env_common.val.TAG_BITS,
    soroban_env_common.val.MINOR_BITS, bind_ok, shr_tag, shr_minor]
  simp only [Result.ok.injEq, u32_eq, UScalar.cast_bv_eq]
  change ((wire.bv >>> 8 >>> 24).setWidth 32) = Value.major wire.bv
  unfold Value.major Value.body
  apply BitVec.eq_of_getElem_eq
  intro index bound
  simp
  have withinBody : 24 + index < 56 := by omega
  simp only [withinBody, decide_true, Bool.true_and]
  congr 1
  omega

private theorem native_type (wire : ErrorWord)
    (kind : stellar_xdr.generated.sc_error_type.ScErrorType) :
    soroban_env_common.error.Error.is_type wire kind =
      .ok (decide ((Value.minor wire.bv).setWidth 32 =
        (IScalar.hcast .U32 (read_discriminant kind)).bv)) := by
  simp [soroban_env_common.error.Error.is_type, soroban_env_common.error.Error.as_val,
    soroban_env_common.val.Val.has_minor, get_minor, lift, u32_eq]

private theorem native_code (wire : ErrorWord)
    (code : stellar_xdr.generated.sc_error_code.ScErrorCode) :
    soroban_env_common.error.Error.is_code wire code =
      .ok (decide (Value.major wire.bv = (IScalar.hcast .U32 (read_discriminant code)).bv)) := by
  simp [soroban_env_common.error.Error.is_code, soroban_env_common.error.Error.as_val,
    soroban_env_common.val.Val.has_major, get_major, lift, u32_eq]

private theorem uint32_eq (a b : BitVec 32) : UInt32.ofBitVec a = UInt32.ofBitVec b ↔ a = b := by
  constructor
  · intro eqBits
    exact congrArg UInt32.toBitVec eqBits
  · exact congrArg UInt32.ofBitVec

private theorem is_contract (word : ErrorWord) :
    soroban_env_common.error.Error.is_type word .Contract = .ok (decide (rawKind word = 0)) := by
  rw [native_type]
  have zero : (0 : UInt32) = UInt32.ofBitVec 0#32 := rfl
  simp only [rawKind, zero, uint32_eq]
  rfl

private theorem is_storage (word : ErrorWord) :
    soroban_env_common.error.Error.is_type word .Storage = .ok (decide (rawKind word = 3)) := by
  rw [native_type]
  have wire : (3 : UInt32) = UInt32.ofBitVec 3#32 := rfl
  simp only [rawKind, wire, uint32_eq]
  rfl

private theorem is_budget (word : ErrorWord) :
    soroban_env_common.error.Error.is_type word .Budget = .ok (decide (rawKind word = 7)) := by
  rw [native_type]
  have wire : (7 : UInt32) = UInt32.ofBitVec 7#32 := rfl
  simp only [rawKind, wire, uint32_eq]
  rfl

private theorem is_internal (word : ErrorWord) :
    soroban_env_common.error.Error.is_code word .InternalError = .ok (decide (rawCode word = 7)) := by
  rw [native_code]
  have wire : (7 : UInt32) = UInt32.ofBitVec 7#32 := rfl
  simp only [rawCode, wire, uint32_eq]
  rfl

private theorem is_limit (word : ErrorWord) :
    soroban_env_common.error.Error.is_code word .ExceededLimit = .ok (decide (rawCode word = 5)) := by
  rw [native_code]
  have wire : (5 : UInt32) = UInt32.ofBitVec 5#32 := rfl
  simp only [rawCode, wire, uint32_eq]
  rfl

private def shouldRecover (kind code : UInt32) : Bool :=
  if kind = 0 then true
  else !(decide (code = 7 ∨ (code = 5 ∧ (kind = 3 ∨ kind = 7))))

private theorem policy_matches (kind code : UInt32) :
    (GuestCall.recoveryCode (.hostError kind code)).isSome = shouldRecover kind code := by
  change (if kind = 0 then some (ScError.mk 0 code) else
    if code = 7 ∨ (code = 5 ∧ (kind = 3 ∨ kind = 7)) then none else some (ScError.mk 2 6)).isSome = _
  by_cases contract : kind = 0
  · simp [shouldRecover, contract]
  · by_cases fatal : code = 7 ∨ (code = 5 ∧ (kind = 3 ∨ kind = 7)) <;>
      simp [shouldRecover, contract, fatal]

private theorem translated_policy (error : host.error.HostError) :
    host.error.HostError.is_recoverable error =
      .ok (shouldRecover (rawKind error.error) (rawCode error.error)) := by
  simp only [host.error.HostError.is_recoverable, is_contract, is_storage, is_budget,
    is_internal, is_limit, bind_ok, shouldRecover]
  by_cases contract : rawKind error.error = 0
  · simp [contract]
  · by_cases internal : rawCode error.error = 7 <;> by_cases limit : rawCode error.error = 5 <;>
      by_cases storage : rawKind error.error = 3 <;> by_cases budget : rawKind error.error = 7 <;>
      simp [contract, internal, limit, storage, budget]

/-- The translated host predicate agrees with GuestCall on every raw error payload. -/
theorem recoverable_matches (error : host.error.HostError) :
    host.error.HostError.is_recoverable error =
      .ok ((GuestCall.recoveryCode (asTrap error.error)).isSome) := by
  rw [translated_policy, asTrap, policy_matches]

private abbrev Caller := soroban_env_common.vmcaller_env.VmCaller host.Host
private abbrev Outcome := core.result.Result Std.U64 host.error.HostError
private abbrev CallResult := Outcome × Caller × (Caller → Caller)

open host.Host.Insts.Soroban_env_commonVmcaller_envVmCallerEnvHostHostError (call try_call)

private def recoverError (error : ProjectedError) : Except ProjectedError Std.U64 :=
  match GuestCall.recoveryCode (asTrap error.word) with
  | none => .error error
  | some masked =>
    if rawKind error.word = 0 then .ok error.word else .ok ⟨GuestError.word masked⟩

private theorem masked_error :
    soroban_env_common.error.Error.from_type_and_code .Context .InvalidAction =
      .ok (⟨GuestError.word ⟨2, 6⟩⟩ : Std.U64) := by
  simp only [soroban_env_common.error.Error.from_type_and_code,
    soroban_env_common.error.Error.from_major_minor,
    soroban_env_common.val.Val.from_major_minor_and_tag,
    soroban_env_common.val.Val.from_body_and_tag, soroban_env_common.val.MINOR_BITS,
    soroban_env_common.val.TAG_BITS, lift, bind_ok]
  have shift24 : (UScalar.cast .U64 (IScalar.hcast .U32
      (read_discriminant stellar_xdr.generated.sc_error_code.ScErrorCode.InvalidAction)) <<<
      (24#usize : Std.Usize)) = .ok (100663296#u64 : Std.U64) := rfl
  rw [shift24, bind_ok]
  have shift8 : (((100663296#u64 : Std.U64) ||| UScalar.cast .U64 (IScalar.hcast .U32
      (read_discriminant stellar_xdr.generated.sc_error_type.ScErrorType.Context))) <<<
      (8#usize : Std.Usize)) = .ok (25769804288#u64 : Std.U64) := rfl
  rw [shift8, bind_ok, bind_ok]
  rfl

private theorem recovery_is_masked (word : ErrorWord) (system : rawKind word ≠ 0)
    {code : ScError} (recovered : GuestCall.recoveryCode (asTrap word) = some code) :
    code = (⟨2, 6⟩ : ScError) := by
  change (if rawKind word = 0 then some (ScError.mk 0 (rawCode word)) else
    if rawCode word = 7 ∨ (rawCode word = 5 ∧ (rawKind word = 3 ∨ rawKind word = 7))
    then none else some (ScError.mk 2 6)) = some code at recovered
  rw [ite_eq_right system] at recovered
  by_cases fatal : rawCode word = 7 ∨ (rawCode word = 5 ∧ (rawKind word = 3 ∨ rawKind word = 7))
  · rw [ite_eq_left fatal] at recovered
    cases recovered
  · rw [ite_eq_right fatal] at recovered
    exact (Option.some.inj recovered).symm

def projectedCall (receiver : host.Host) (address symbol args : Std.U64) (recover : Bool) :
    Except ProjectedError Std.U64 :=
  match receiver.unpack args with
  | .error error => .error error
  | .ok unpacked =>
    match receiver.resolve address with
    | .error error => .error error
    | .ok target =>
      match receiver.invoke target symbol unpacked.slice 0 false false with
      | .ok value => .ok value
      | .error error => if recover then recoverError error else .error error

private def receipt (result : Except ProjectedError Std.U64) (caller : Caller) : Result CallResult :=
  .ok (asRustResult result, caller, fun value => value)

/-- The actual translated methods preserve the VM caller and agree with the
GuestCall error policy after the two native input helpers have succeeded. -/
theorem call_projects (receiver : host.Host) (caller : Caller)
    (address symbol args : Std.U64) (recover : Bool) :
    host.native_contract_call_projection receiver caller address symbol args recover =
      receipt (projectedCall receiver address symbol args recover) caller := by
  cases unpacked : receiver.unpack args with
  | error error =>
    cases recover <;>
      simp [host.native_contract_call_projection, call, try_call, projectedCall,
        host.conversion.Host.call_args_from_obj, asRustResult, unpacked, receipt,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | ok items =>
    cases resolved : receiver.resolve address with
    | error error =>
      cases recover <;>
        simp [host.native_contract_call_projection, call, try_call, projectedCall,
          host.conversion.Host.call_args_from_obj, host.data_helper.Host.contract_id_from_address,
          asRustResult, unpacked, resolved, receipt, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | ok target =>
      cases invoked : receiver.invoke target symbol items.slice 0 false false with
      | ok value =>
        cases recover <;>
          simp [host.native_contract_call_projection, call, try_call, projectedCall,
            host.conversion.Host.call_args_from_obj, host.data_helper.Host.contract_id_from_address,
            host.frame.Host.call_n_internal, host.frame.CallParams.default_external_call,
            host.frame.ContractReentryMode.toCode, alloc.vec.Vec.as_slice, asRustResult,
            unpacked, resolved, invoked, receipt, core.result.Result.Insts.CoreOpsTry.branch]
      | error error =>
        cases recover
        · simp [host.native_contract_call_projection, call, projectedCall,
            host.conversion.Host.call_args_from_obj, host.data_helper.Host.contract_id_from_address,
            host.frame.Host.call_n_internal, host.frame.CallParams.default_external_call,
            host.frame.ContractReentryMode.toCode, alloc.vec.Vec.as_slice, asRustResult,
            unpacked, resolved, invoked, receipt, core.result.Result.Insts.CoreOpsTry.branch,
            soroban_env_common.symbol.Symbol.to_val, soroban_env_common.val.VecObject.to_val,
            lift, host.Host.Insts.Soroban_env_hostHostErrorErrorHandler.error]
        · simp only [host.native_contract_call_projection, try_call, projectedCall, receipt,
            host.conversion.Host.call_args_from_obj, host.data_helper.Host.contract_id_from_address,
            host.frame.Host.call_n_internal, host.frame.CallParams.default_external_call,
            host.frame.ContractReentryMode.toCode, alloc.vec.Vec.as_slice, asRustResult,
            unpacked, resolved, invoked, core.result.Result.Insts.CoreOpsTry.branch,
            soroban_env_common.symbol.Symbol.to_val, soroban_env_common.val.VecObject.to_val,
            lift, host.Host.Insts.Soroban_env_hostHostErrorErrorHandler.error, bind_ok,
            recoverable_matches, ProjectedError.toHostError, is_contract,
            ↓reduceIte, soroban_env_common.error.Error.to_val, masked_error, recoverError]
          cases recovery : GuestCall.recoveryCode (asTrap error.word) with
          | none => rfl
          | some exposed =>
            by_cases contract : rawKind error.word = 0
            · simp [contract]
            · rw [recovery_is_masked error.word contract recovery]
              simp [contract]

#audit_soroban_theorem NativeContractCall.recoverable_matches
#audit_soroban_theorem NativeContractCall.call_projects

end NativeContractCall
