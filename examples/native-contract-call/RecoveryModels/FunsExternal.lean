import NativeContractCall.Code.Types

open Aeneas Aeneas.Std

namespace NativeContractCall.Code

def soroban_env_common.val.TAG_BITS : Result Std.Usize := .ok 8#usize
def soroban_env_common.val.MINOR_BITS : Result Std.Usize := .ok 24#usize
def soroban_env_common.val.MINOR_MASK : Result Std.U64 := .ok 16777215#u64

def alloc.vec.Vec.as_slice {T : Type _} (_ : Type _) (items : alloc.vec.Vec T) :
    Result (Slice T) := .ok items.slice

def soroban_env_common.symbol.Symbol.to_val (symbol : soroban_env_common.symbol.Symbol) :
    Result soroban_env_common.val.Val := .ok symbol

def soroban_env_common.val.VecObject.to_val (args : soroban_env_common.val.VecObject) :
    Result soroban_env_common.val.Val := .ok args

def ProjectedError.toHostError (error : ProjectedError) : host.error.HostError :=
  ⟨error.word, error.diagnostics⟩

def asRustResult {α : Type} : Except ProjectedError α → core.result.Result α host.error.HostError
  | .ok result => .Ok result
  | .error error => .Err error.toHostError

def host.conversion.Host.call_args_from_obj (receiver : host.Host)
    (args : soroban_env_common.val.VecObject) :
    Result (core.result.Result (alloc.vec.Vec soroban_env_common.val.Val) host.error.HostError) :=
  .ok (asRustResult (receiver.unpack args))

def host.data_helper.Host.contract_id_from_address (receiver : host.Host)
    (address : soroban_env_common.val.AddressObject) :
    Result (core.result.Result stellar_xdr.generated.contract_id.ContractId host.error.HostError) :=
  .ok (asRustResult (receiver.resolve address))

/-- The translated methods discard this returned diagnostic error.
Diagnostic event effects lie outside the result projection. -/
def host.Host.Insts.Soroban_env_hostHostErrorErrorHandler.error (_ : host.Host)
    (word : soroban_env_common.error.Error) (_ : Str) (_ : Slice soroban_env_common.val.Val) :
    Result host.error.HostError := .ok ⟨word, none⟩

def host.frame.ContractReentryMode.toCode : host.frame.ContractReentryMode → Nat
  | .Prohibited => 0
  | .SelfAllowed => 1
  | .Allowed => 2

def host.frame.Host.call_n_internal (receiver : host.Host)
    (target : stellar_xdr.generated.contract_id.ContractId)
    (func : soroban_env_common.symbol.Symbol) (args : Slice soroban_env_common.val.Val)
    (params : host.frame.CallParams) :
    Result (core.result.Result soroban_env_common.val.Val host.error.HostError) :=
  .ok (asRustResult (receiver.invoke target func args params.reentry_mode.toCode
    params.internal_host_call params.treat_missing_function_as_noop))

end NativeContractCall.Code
