module
public import Aeneas
public import NativeDispatchU32.Code.Types
@[expose] public section

open Aeneas Aeneas.Std

namespace NativeDispatchU32.Code

/-- Restrict the validity model to the U32 branch of Val::is_good. The linked
    proof checks this branch against the separately translated Val implementation. -/
def soroban_env_common.val.Val.is_good (value : soroban_env_common.val.Val) : Result _root_.Bool :=
  if value.bv.extractLsb' 0 8 = 4 then .ok (decide (value.bv.extractLsb' 8 24 = 0))
  else .fail .panic

/-- Object's ValConvert implementation selects the native object-tag range. -/
def soroban_env_common.object.Object.Insts.CoreConvertTryFromValConversionError.try_from
    (value : soroban_env_common.val.Val) :
    Result (core.result.Result soroban_env_common.object.Object soroban_env_common.val.ConversionError) :=
  let tag := (value.bv.extractLsb' 0 8).toNat
  .ok (if 63 < tag ∧ tag < 80 then .Ok value else .Err ())

def soroban_env_common.env.EnvBase.check_obj_integrity.default
    {Self Err : Type _} (_ : soroban_env_common.env.EnvBase Self Err) (_ : Self)
    (_ : soroban_env_common.object.Object) : Result (core.result.Result Unit Err) := .fail .panic

/- The return proof excludes these input-marshalling and trap arms. A failure
   here keeps them from introducing a successful result into the projection. -/

def soroban_env_common.num.U32Val.Insts.Soroban_env_commonValWasmiMarshal.try_marshal_from_value
    (_ : soroban_wasmi.value.Value) : Result (Option soroban_env_common.num.U32Val) := .fail .panic

@[trait_default]
def vm.dispatch.RelativeObjectConversion.try_marshal_from_relative_value.default
    {Self : Type _} (_ : vm.dispatch.RelativeObjectConversion Self) (_ : soroban_wasmi.value.Value)
    (_ : host.Host) : Result (core.result.Result Self wasmi_core.trap.Trap) := .fail .panic

def wasmi_core.trap.Trap.Insts.CoreConvertFromTrapCode.from
    (_ : wasmi_core.trap.TrapCode) : Result wasmi_core.trap.Trap := .fail .panic

def vm.dispatch.proof_dispatch_trap_from_host_error
    (_ : host.error.HostError) : Result wasmi_core.trap.Trap := .fail .panic

def soroban_env_common.env.proof_dispatch_invalid_value :
    Result soroban_env_common.error.Error := .fail .panic

end NativeDispatchU32.Code
