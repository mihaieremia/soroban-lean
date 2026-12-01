module
public import Aeneas
@[expose] public section

open Aeneas.Std

/-- The normal-path projection retains the borrowed referent. -/
abbrev alloc.rc.Rc (T : Type _) := T

@[rust_type "core::cell::RefMut" (mutRegions := #[0])]
abbrev core.cell.RefMut (T : Type _) := T

/-- The context stack's Rust RefCell boundary retains its borrow counter
and the live vector. A RefMut is projected to the borrowed contents. -/
structure core.cell.RefCell (T : Type _) where
  borrowCount : Int
  contents : T

abbrev core.cell.BorrowMutError := Unit

abbrev soroban_wasmi.func.caller.Caller (_ : Type _) := U64

structure NativeStorageHas.Code.ErrorPayload where
  kind : UInt32
  code : UInt32

abbrev soroban_env_common.error.Error := NativeStorageHas.Code.ErrorPayload

abbrev stellar_xdr.generated.StringM (_ : U32) := ByteArray
abbrev stellar_xdr.generated.sc_val.ScVal := ByteArray

abbrev stellar_xdr.generated.sc_contract_instance.ScContractInstance := ByteArray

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

abbrev host.prng.Prng := Unit
abbrev host.frame.Frame := Option ByteArray

structure InstanceContextInput where
  instanceBytes : Option ByteArray
  cached : Option (HostCall (Option U64) × Bool)
  linearMemCharged : U64

structure DurableStorageInput where
  footprint : HostCall (Option Bool)
  entries : HostCall (Option (Option (ByteArray × Option U32)))

structure host.Host where
  decorate : host.error.HostError → Option U64 → Result host.error.HostError
  toStorageScVal : U64 → HostCall ByteArray
  currentContractId : HostCall (Aeneas.Std.Array U8 32#usize)
  budget : budget.Budget
  currentContext : HostCall InstanceContextInput
  decodeInstance : ByteArray → HostCall (HostCall (Option U64))
  durableStorage : HostCall DurableStorageInput

end NativeStorageHas.Code
