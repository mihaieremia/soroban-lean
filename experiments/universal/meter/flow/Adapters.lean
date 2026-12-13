import ProofTracker

/-! A snapshot of the shared Budget pointer. The raw translation does not return
the poststate of a call through shared RefCell, so these adapters are used only
to prove the result and explicit fuel state, never shared budget persistence. -/
namespace srbl_host30
open Aeneas Aeneas.Std
open soroban_env_host.budget
open stellar_xdr.generated.sc_error_type stellar_xdr.generated.sc_error_code

structure soroban_env_host.budget.Budget where
  snapshot : BudgetImpl
  available : Bool

abbrev soroban_env_host.host.Host := Budget
abbrev soroban_env_common.val.Val := U64

def soroban_env_host.host.Host.budget_ref (h : Budget) : Result Budget := .ok h

def soroban_env_host.host.error.Host.err (_ : Budget)
    (t : ScErrorType) (e : ScErrorCode) (_ : Str) (_ : Slice U64) :
    Result soroban_env_host.host.error.HostError := .ok (t.ctorIdx, e.ctorIdx)

namespace FlowAccess

def deref (b : Budget) : Result Budget := .ok b

def borrow (b : Budget) : Result
    (core.result.Result BudgetImpl soroban_env_common.error.Error × Unit) :=
  .ok ((if b.available then .Ok b.snapshot else .Err (2,7)), ())

def read (b : BudgetImpl) : Result BudgetImpl := .ok b

def write (b : BudgetImpl) : Result (BudgetImpl × Unit × Unit) := .ok (b, (), ())

end FlowAccess
end srbl_host30
