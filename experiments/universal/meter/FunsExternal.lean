import Meter.Types

open Aeneas Aeneas.Std srbl_host30
open stellar_xdr.generated.sc_error_type stellar_xdr.generated.sc_error_code

def core.num.U64.saturating_mul (x y : Std.U64) : Result Std.U64 :=
  .ok ⟨BitVec.ofNat 64 (min (x.val * y.val) (2^64 - 1))⟩

def soroban_env_common.error.Error.from_type_and_code
    (t : ScErrorType) (c : ScErrorCode) : Result soroban_env_common.error.Error :=
  .ok (t.ctorIdx, c.ctorIdx)

def soroban_env_common.error.Error.Insts.CoreConvertFromPairScErrorTypeScErrorCode.from
    (e : ScErrorType × ScErrorCode) : Result soroban_env_common.error.Error :=
  soroban_env_common.error.Error.from_type_and_code e.1 e.2

def soroban_env_host.host.error.HostError.Insts.CoreConvertFrom.from {T : Type}
    (conv : core.convert.From soroban_env_common.error.Error T) :
    T → Result soroban_env_host.host.error.HostError := conv.«from»
