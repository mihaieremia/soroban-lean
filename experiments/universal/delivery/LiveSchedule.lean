import MeterBridge
import LiveProof

namespace SorobanUniversal.Sequence.LiveSchedule
open Aeneas Aeneas.Std srbl_host30 ProductionFlow Metered
open soroban_env_host.budget soroban_wasmi.store
open BudgetWriteback

/-- All three operations take try_borrow_mut_or_err, including
    Budget.get_wasmi_fuel_remaining (budget.rs:1528). -/
def load (h : Heap) (p : Nat) (f : Fuel) (disabled : Option Xdr) (_phase : Phase) : Input :=
  ⟨BudgetWriteback.project h p, f, disabled⟩

theorem exclusive (h : Heap) (p : Nat) (f : Fuel) (disabled : Option Xdr) (phase : Phase) :
    (load h p f disabled phase).budget.available = true ↔ (h p).flag = 0 := by
  simp [load, BudgetWriteback.project]

theorem shared_refuses_refill (h : Heap) (p : Nat) (f : Fuel) (disabled : Option Xdr)
    (shared : (h p).flag = 1) :
    (load h p f disabled .replenish).budget.available = false := by
  simp [load, BudgetWriteback.project, shared]

def after (h : Heap) (p : Nat) (f : Fuel) (disabled : Option Xdr) : Phase → Heap
  | .settlement => if disabled.isSome then h else
      (BudgetWriteback.step h p .WasmInsnExec (used f)).2
  | .dispatch => (BudgetWriteback.step h p .DispatchHostFunction 1#u64).2
  | .replenish => h

theorem commit (h : Heap) (p : Nat) (f : Fuel) (disabled : Option Xdr) (phase : Phase) :
    let out := outcome (load h p f disabled phase) phase
    after h p f disabled phase = setValue h p out.2.2 := by
  have same : setValue h p (h p).value = h := by
    funext q
    by_cases eq : q = p <;> simp [eq, setValue]
  cases phase <;> cases disabled <;> by_cases free : (h p).flag = 0#64 <;>
    simp [load, after, outcome, BudgetWriteback.step, BudgetWriteback.project, update, same, free]

theorem retained (base : Methods) (h : Heap) (p : Nat) (f : Fuel)
    (disabled : Option Xdr) (phase : Phase) :
    ∃ out, raw base (load h p f disabled phase) phase = .ok out ∧
      ∀ q, (after h p f disabled phase q).flag = (h q).flag ∧
        (after h p f disabled phase q).value = if q = p then out.2.2 else (h q).value := by
  refine ⟨_, Metered.extracted _ _ _, ?_⟩
  intro q
  rw [commit]
  by_cases eq : q = p <;> simp [setValue, eq]

/-- For either debit, use the actual shared-reference path projection. -/
def mutate (h : Heap) (p : Nat) (f : Fuel) (disabled : Option Xdr) :
    Phase → Result Heap
  | .settlement => do
    if disabled.isSome then Result.ok h else
      let r ← bulk h p .WasmInsnExec (used f)
      Result.ok r.2
  | .dispatch => do
    let r ← single h p .DispatchHostFunction
    Result.ok r.2
  | .replenish => Result.ok h

theorem mutation (h : Heap) (p : Nat) (f : Fuel) (disabled : Option Xdr) (phase : Phase) :
    mutate h p f disabled phase =
      .ok (setValue h p (outcome (load h p f disabled phase) phase).2.2) := by
  rw [← commit]
  cases phase <;> cases disabled <;>
    simp [mutate, after, bulk_correct, single_correct, bind_ok]

structure Resources where
  heap : Heap
  ptr : Nat
  fuel : Fuel
  disabled : Option Xdr

variable {S T E : Type}

abbrev World (S : Type) := Bridge.State (Resources × S)
abbrev Convert (S E : Type) := Phase → Xdr → World S → E × World S

def post (s : World S) (out : Output) : World S :=
  let r := s.rest.1
  {s with rest := ({r with heap := setValue r.heap r.ptr out.2.2, fuel := out.2.1}, s.rest.2)}

def access (convert : Convert S E) : Access (World S) E where
  load phase s := let r := s.rest.1; load r.heap r.ptr r.fuel r.disabled phase
  commit phase out s :=
    let next := post s out
    match out.1 with
    | .Ok _ => (.ok (), next)
    | .Err e =>
      let (fault, t) := convert phase e next
      (.error fault, t)

theorem committed (convert : Convert S E) (s : World S) (p : Phase) :
    let r := s.rest.1
    let out := outcome (load r.heap r.ptr r.fuel r.disabled p) p
    mutate r.heap r.ptr r.fuel r.disabled p = .ok (post s out).rest.1.heap ∧
    Metered.step (access convert) p s =
      match out.1 with
      | .Ok _ => (.ok (), post s out)
      | .Err e =>
        let (fault, t) := convert p e (post s out)
        (.error fault, t) :=
  ⟨mutation _ _ _ _ _, rfl⟩

def keep (π : S → T) (r : Resources × S) := (r.1, π r.2)

theorem related (π : S → T) (x : Convert S E) (y : Convert T E)
    (diag : ∀ p e s, ((x p e s).1, Bridge.project (keep π) (x p e s).2) =
      y p e (Bridge.project (keep π) s)) :
    Related (Bridge.project (keep π)) (access x) (access y) := by
  refine ⟨fun _ _ => rfl, ?_⟩
  intro p s
  let out := outcome ((access x).load p s) p
  change (((access x).commit p out s).1, _) = (access y).commit p out _
  change (((access x).commit p out s).1, Bridge.project (keep π) ((access x).commit p out s).2) = _
  simp only [access]
  cases h : out.1 with
  | Ok => rfl
  | Err e =>
    change _ = (Except.error (y p e (Bridge.project (keep π) (post s out))).1,
      (y p e (Bridge.project (keep π) (post s out))).2)
    rw [← diag]

end SorobanUniversal.Sequence.LiveSchedule
#assert_module_standard_axioms
#emit_soroban_theorem_type SorobanUniversal.Sequence.LiveSchedule.commit
#emit_soroban_theorem_type SorobanUniversal.Sequence.LiveSchedule.retained
#emit_soroban_theorem_type SorobanUniversal.Sequence.LiveSchedule.mutation
#emit_soroban_theorem_type SorobanUniversal.Sequence.LiveSchedule.committed
#emit_soroban_theorem_type SorobanUniversal.Sequence.LiveSchedule.related
#emit_soroban_theorem_type SorobanUniversal.Sequence.LiveSchedule.exclusive
#emit_soroban_theorem_type SorobanUniversal.Sequence.LiveSchedule.shared_refuses_refill
