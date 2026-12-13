import LiveProof

namespace ShadowBudget
open BudgetWriteback Aeneas Aeneas.Std srbl_host30 ProductionMeter
open soroban_env_host.budget

def mode (h : Heap) (p : Nat) (v : Bool) : Heap :=
  setValue h p {(h p).value with is_in_shadow_mode := v}

def allowed (b : BudgetImpl) : Bool :=
  !(exceeded b.cpu_insns true || exceeded b.mem_bytes true)

def enter (p : Nat) (h : Heap) : Bool × Bool × Heap :=
  if (h p).flag = 0 then
    (allowed (h p).value, (h p).value.is_in_shadow_mode, mode h p true)
  else (false, false, h)

def leave (p : Nat) (prev : Bool) (h : Heap) : Heap :=
  if (h p).flag = 0 then mode h p prev else h

def shadow (p : Nat) (f : Heap → Heap) (h : Heap) : Heap :=
  let (go, prev, started) := enter p h
  leave p prev (if go then f started else started)

end ShadowBudget
#assert_module_standard_axioms
