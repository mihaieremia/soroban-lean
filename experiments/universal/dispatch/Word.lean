import Relative
import Marshal
import SorobanLean.Host.Value
import SorobanLean.ProofAudit

namespace DispatchWord
open Aeneas Aeneas.Std srbl_host30
open SorobanLean.Host.Value
open soroban_env_common.val

theorem packed (x : U32) :
    sequence_word x = .ok (.I64 ⟨fromU32 x.bv⟩) := by
  simp only [sequence_word, core.convert.IntoFrom.into,
    soroban_env_common.num.U32Val.Insts.CoreConvertFromU32.from,
    Val.Insts.CoreConvertFromU32.from, Val.Insts.CoreConvertFromU32Val.from,
    soroban_env_common.num.U32Val.Insts.Soroban_env_commonValWasmiMarshal.marshal_from_self,
    Val.Insts.Soroban_env_commonValWasmiMarshal.marshal_from_self,
    UScalar.ofNatCore_val_eq, UScalarTy.U64_numBits_eq, UScalarTy.U32_numBits_eq,
    bind_ok, Nat.reduceLT, ite_true, Result.ok.injEq, UScalar.cast_bv_eq, UScalar.bv_or,
    soroban_env_common.num.Val.from_u32, Val.from_major_minor_and_tag,
    Val.from_body_and_tag, Val.get_payload, soroban_env_common.num.U32Val.to_val, lift,
    HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft, MINOR_BITS,
    TAG_BITS]
  apply congrArg soroban_wasmi.value.Value.I64
  rw [IScalar.eq_equiv_bv_eq, UScalar.hcast_bv_eq, UScalar.bv_or]
  change (((x.bv.setWidth 64 <<< 24) ||| 0#64) <<< 8) ||| 4#64 = _
  rw [fromU32, packFields_shift_or]
  simp [SorobanLean.Host.Value.Tag.u32Val]

open soroban_env_common.num.U32Val.Insts.Soroban_env_hostVmDispatchRelativeObjectConversion

variable {HostTy ErrorTy TrapTy : Type}

theorem absolute_identity (v : soroban_env_common.num.U32Val) (host : HostTy) :
    absolute_to_relative (ErrorTy := ErrorTy) v host =
      .ok (core.result.Result.Ok v) := by rfl

def returnWord (trapFrom : core.convert.From TrapTy ErrorTy) (host : HostTy) (x : U32) :
    Result (core.result.Result soroban_wasmi.value.Value TrapTy) := do
  let v ← core.convert.IntoFrom.into soroban_env_common.num.U32Val.Insts.CoreConvertFromU32 x
  marshal_relative_from_self trapFrom v host

theorem dispatch_return (trapFrom : core.convert.From TrapTy ErrorTy) (host : HostTy) (x : U32) :
    returnWord trapFrom host x = .ok (.Ok (.I64 ⟨fromU32 x.bv⟩)) := by
  simp only [returnWord, marshal_relative_from_self, absolute_identity, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  rw [← Aeneas.Std.bind_assoc, ← sequence_word, packed, bind_ok]
end DispatchWord
#assert_module_standard_axioms
#emit_soroban_theorem_type DispatchWord.packed
#emit_soroban_theorem_type DispatchWord.absolute_identity
#emit_soroban_theorem_type DispatchWord.dispatch_return
