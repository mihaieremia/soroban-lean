import Escalation
import EventMeter

namespace EventPush
open SorobanUniversal.Sequence.Escalation Failure.Diagnostic Aeneas Aeneas.Std
open srbl_host30 BudgetWriteback stellar_xdr.generated.contract_cost_type

inductive Entry (A : Type) where
  | prior (payload : A)
  | diagnostic (value : DiagnosticEvent)

structure State (H A : Type) where
  heap : Heap
  budgetId : Nat
  contractId : Option (BitVec 256)
  events : List (Entry A)
  rest : H

variable {H A : Type}

def push (e : DiagnosticEvent) (s : State H A) : State H A :=
  {s with events := append s.events (.diagnostic e)}

def sampled (s : State H A) := s.contractId

def bill (h : Heap) (p : Nat) (ty : ContractCostType) (i : U64) : ProductionMeter.Status × Heap :=
  if (h p).flag = 0 then
    let r := inputCharge (h p).value ty 1#u64 i
    (r.1, setValue h p r.2)
  else (.Err ProductionFlow.conflict, h)

theorem live_correct (h : Heap) (p : Nat) (ty : ContractCostType) (i : U64) :
    live h p ty i = .ok (bill h p ty i) := by
  have locked : (setFlag h p (0 - 1) p).value = (h p).value := by simp [setFlag]
  by_cases free : (h p).flag = 0
  · simp only [live, bill, free, ite_true, locked, inputCharge_refines, Aeneas.Std.uncurry,
      bind_ok, release h p _ free]
  · simp only [live, bill, ite_eq_right free]

def payments (p : Nat) : List (ContractCostType × U64) → Heap → Bool × Heap
  | [], h => (true, h)
  | (ty, i) :: xs, h =>
    let r := bill h p ty i
    match r.1 with
    | .Err _ => (false, r.2)
    | .Ok _ => payments p xs r.2

def execute (p : Nat) : List (ContractCostType × U64) → Heap → Result (Bool × Heap)
  | [], h => .ok (true, h)
  | (ty, i) :: xs, h => do
    let (status, post) ← live h p ty i
    match status with
    | .Err _ => .ok (false, post)
    | .Ok _ => execute p xs post

theorem execute_correct (p : Nat) (xs : List (ContractCostType × U64)) (h : Heap) :
    execute p xs h = .ok (payments p xs h) := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨ty,i⟩ := x
    simp only [execute, live_correct, Aeneas.Std.uncurry, bind_ok, payments]
    cases (bill h p ty i).1 <;> simp [ih]

theorem costs : requests =
    [(.MemCpy, 24#u64), (.MemAlloc, 49#u64), (.MemCpy, 49#u64)] := rfl

def stage (other : Stage → State H A → Bool × State H A) : Stage → State H A → Bool × State H A
  | .charge, s =>
    let r := payments s.budgetId requests s.heap
    (r.1, {s with heap := r.2})
  | k, s => other k s

def hooks (ops : Ops (State H A)) : Hooks (State H A) :=
  ⟨{ops with stage := stage ops.stage}, sampled, push⟩

theorem charge_exact (ops : Ops (State H A)) (bits : U64) (msg : String) (s : State H A) :
    (adapt (hooks ops) bits msg).stage .charge s =
      let r := payments s.budgetId requests s.heap
      (r.1, {s with heap := r.2, events := if r.1 then
        s.events ++ [.diagnostic ⟨s.contractId, [184138151694, bits.bv], [msg.toUTF8], true⟩]
        else s.events}) := by
  unfold hooks adapt
  simp only [stage]
  cases payments s.budgetId requests s.heap with
  | mk ok post => cases ok <;> rfl

theorem preserve_prior (ops : Ops (State H A)) (bits : U64) (msg : String) (s : State H A)
    (n : Nat) (old : n < s.events.length) :
    ((adapt (hooks ops) bits msg).stage .charge s).2.events[n]? = s.events[n]? := by
  rw [charge_exact]
  simp only
  split
  · exact List.getElem?_append_left old
  · rfl
end EventPush
#emit_soroban_theorem_type EventPush.live_correct
#emit_soroban_theorem_type EventPush.execute_correct
#emit_soroban_theorem_type EventPush.costs
#emit_soroban_theorem_type EventPush.charge_exact
#emit_soroban_theorem_type EventPush.preserve_prior
#assert_module_standard_axioms
