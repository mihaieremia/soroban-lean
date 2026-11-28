module
public import NativeFuelSettlement.Code.Types
@[expose] public section

open Aeneas Aeneas.Std

namespace NativeFuelSettlement.Code

open stellar_xdr.generated.contract_cost_type (ContractCostType)
open stellar_xdr.generated.sc_error_type (ScErrorType)
open stellar_xdr.generated.sc_error_code (ScErrorCode)

def host.Host.Insts.Soroban_env_hostBudgetAsBudget.as_budget (host : host.Host) :
    Result budget.Budget :=
  .ok host

def budget.Budget.bulk_charge (self : budget.Budget) (kind : ContractCostType)
    (iterations : U64) (input : Option U64) :
    Result (core.result.Result Unit host.error.HostError) :=
  self.charge (read_discriminant kind) iterations input

def budget.Budget.get_wasmi_fuel_remaining (self : budget.Budget) :
    Result (core.result.Result U64 host.error.HostError) :=
  self.available

/-- The sibling refill method uses this projected error constructor. -/
def host.error.Host.err (_ : host.Host) (kind : ScErrorType) (code : ScErrorCode)
    (_ : Str) (_ : Slice soroban_env_common.val.Val) : Result host.error.HostError :=
  .ok ⟨(read_discriminant kind).val.toNat * 2^32 + (read_discriminant code).val.toNat⟩

end NativeFuelSettlement.Code
