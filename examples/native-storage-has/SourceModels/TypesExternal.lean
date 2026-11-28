module
public import Aeneas
@[expose] public section

open Aeneas.Std

/-- The normal-path projection retains the borrowed referent. -/
abbrev alloc.rc.Rc (T : Type _) := T
structure NativeStorageHas.Code.ErrorPayload where
  kind : UInt32
  code : UInt32

abbrev soroban_env_common.error.Error := NativeStorageHas.Code.ErrorPayload
abbrev soroban_env_common.val.Val := U64

abbrev stellar_xdr.generated.StringM (_ : U32) := ByteArray
abbrev stellar_xdr.generated.sc_val.ScVal := ByteArray

namespace NativeStorageHas.Code

abbrev host.error.HostError := ErrorPayload
abbrev host.ledger_entry.LazyLedgerEntry := ByteArray
abbrev HostCall (T : Type) := Result (core.result.Result T host.error.HostError)

structure budget.Budget where
  keyAllocation : HostCall Unit

/-- Supply the return for the selected key and budget of one metered lookup.
    Its comparison, charging, and error effects are resolved at this boundary. -/
abbrev host.metered_map.MeteredOrdMap (_K : Type _) (V : Type) (_Ctx : Type _) :=
  Result (core.result.Result (Option V) host.error.HostError)

structure host.Host where
  decorate : host.error.HostError → Option U64 → Result host.error.HostError
  toStorageScVal : U64 → HostCall ByteArray
  currentContractId : HostCall (Aeneas.Std.Array U8 32#usize)
  budget : budget.Budget

end NativeStorageHas.Code
