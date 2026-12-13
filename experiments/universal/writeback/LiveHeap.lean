import Aligned

namespace BudgetWriteback
open Aeneas Aeneas.Std srbl_host30 ProductionMeter
open soroban_env_host.budget
open stellar_xdr.generated.contract_cost_type

/-- View at a valid live Rc allocation. Other allocations can be read via any other name. -/
structure Cell where
  flag : BitVec 64
  value : BudgetImpl

abbrev Heap := Nat → Cell

def setFlag (h : Heap) (p : Nat) (f : BitVec 64) : Heap :=
  fun i => if i = p then { h p with flag := f } else h i

def setValue (h : Heap) (p : Nat) (v : BudgetImpl) : Heap :=
  fun i => if i = p then { h p with value := v } else h i

def project (h : Heap) (p : Nat) : Budget :=
  ⟨(h p).value, decide ((h p).flag = 0)⟩

def step (h : Heap) (p : Nat) (ty : ContractCostType) (n : U64) : Status × Heap :=
  if (h p).flag = 0 then
    let updated := ProductionMeter.charge (h p).value ty n
    (updated.1, setValue h p updated.2)
  else (.Err ProductionFlow.conflict, h)

end BudgetWriteback
#assert_module_standard_axioms
