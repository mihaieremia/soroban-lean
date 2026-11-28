import NativeDispatchControl.Code.Types

open Aeneas Aeneas.Std

namespace NativeDispatchControl.Code.vm.dispatch.ledger_proof

abbrev Caller := soroban_wasmi.func.caller.Caller host.Host
abbrev VmCaller := soroban_env_common.vmcaller_env.VmCaller host.Host
abbrev Trap := wasmi_core.trap.Trap

def rustResult : Except E T → core.result.Result T E
  | .ok value => .Ok value
  | .error error => .Err error

def leanResult : core.result.Result T E → Except E T
  | .Ok value => .ok value
  | .Err error => .error error

def clone_dispatch_host (caller : Caller) : Result host.Host := .ok caller.1

def settle_dispatch_fuel (caller : Caller) (host : host.Host) :
    Result (core.result.Result Unit Trap × Caller × (Caller → Caller)) :=
  let (status, state) := host.settle caller.2
  .ok (rustResult status, (caller.1, state), id)

def charge_dispatch_host (caller : Caller) (host : host.Host) :
    Result (core.result.Result Unit Trap × Caller × (Caller → Caller)) :=
  let (status, state) := host.charge caller.2
  .ok (rustResult status, (caller.1, state), id)

def invoke_getter (getter : Getter) (host : host.Host) (caller : VmCaller) :
    Result (core.result.Result U64 U64 × VmCaller × (VmCaller → VmCaller)) :=
  match caller with
  | none => .fail .undef
  | some caller =>
    let (status, state) := host.invoke getter caller.2
    .ok (rustResult status, some (caller.1, state), id)

def invoke_get_ledger_version := invoke_getter .version
def invoke_get_ledger_sequence := invoke_getter .sequence
def invoke_get_max_live_until_ledger := invoke_getter .maxLiveUntil

def augment_dispatch_result (host : host.Host) (status : core.result.Result U64 U64) :
    Result (core.result.Result U64 U64) :=
  .ok (rustResult (host.augment (leanResult status)))

def validate_dispatch_result (value : U64) (host : host.Host) :
    Result (core.result.Result U64 Trap) :=
  .ok (rustResult (host.validate value))

def marshal_dispatch_result (value : U64) (host : host.Host) :
    Result (core.result.Result soroban_wasmi.value.Value Trap) :=
  .ok (rustResult ((host.marshal value).map fun
    | .inl i32 => .I32 i32
    | .inr i64 => .I64 i64))

def bad_dispatch_signature : Result Trap := .ok .typeMismatch

def escalate_dispatch_error (host : host.Host) (error : U64) (_message : Str) : Result Trap :=
  .ok (host.escalate error)

def refill_ledger_dispatch (caller : VmCaller) (host : host.Host) :
    Result (core.result.Result Unit Trap × VmCaller × (VmCaller → VmCaller)) :=
  match caller with
  | none => .fail .undef
  | some caller =>
    let (status, state) := host.refill caller.2
    .ok (rustResult status, some (caller.1, state), id)

end NativeDispatchControl.Code.vm.dispatch.ledger_proof
