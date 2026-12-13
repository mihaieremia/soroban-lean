import Observed

namespace SorobanUniversal.Sequence.Observed
open CallerSelect Joined Bridge Delivery LiveSchedule srbl_Body srbl_loan
set_option linter.concreteInstances false

theorem success_path (t : Inputs) :
    (execute t Projected.program).2 = .success ↔
      CallerFlow.Step.lookup ∈ (execute t Projected.program).1 ∧
      t .augmentedOk = true ∧ t .isI64 = true ∧ t .lookupOk = true ∧ t .refillOk = true := by
  rw [selected]
  unfold expected
  split_ifs <;> simp_all [construct, finish, CallerSelect.access] <;> split_ifs <;> simp_all

theorem next {P E B : Type} (a : Step P E Unit) (b : Step P E B) (s : P) :
    ((bindStep a (fun _ => b)) s).1.isOk = true ↔
    (a s).1.isOk = true ∧ (b (a s).2).1.isOk = true := by
  unfold bindStep
  cases a s with
  | mk r u => cases r <;> simp [Except.isOk, Except.toBool]

variable {S D : Type} [C : CallerModel] [L : Errors] [F : @Factory L]
    (ops : Validation.Operations (World S) (Err D))
    (trap : Aeneas.Std.core.convert.From (Trap D) (Err D))
    (rp : Report (Resources × S) (Err D)) (p : Getter (World S) (Trap D) (Err D))
    (x : Traced.Sites (World S) (Trap D) D) (cx : Convert S (Trap D))
    (r : Raise (World S) D) (token : World S → C.value) (s : World S)

local notation "d₃" => actual ops trap rp p x cx r token

theorem pending (v : Except (Err D) Bits) :
    (((d₃).deliver v s).1.isOk = true) ↔
      v.isOk = true ∧ ((d₃).refill s).1.isOk = true := by
  cases v with
  | error e =>
    change ((bindStep (d₃).refill (fun _ => stop (.error (.host ⟨(), (r e.error s).1⟩))))
      (r e.error s).2 : Except (Trap D) Word × World S).1.isOk = true ↔ _
    rw [next]
    simp [stop, Except.isOk, Except.toBool]
  | ok n =>
    change ((bindStep (d₃).refill (fun _ => stop (.ok (SorobanLean.Host.Value.fromU32 n))))
      s).1.isOk = true ↔ _
    rw [next]
    simp [stop, Except.isOk, Except.toBool]

theorem agrees :
    (execute (guards ops trap rp p x cx r token s) Projected.program).2 = .success ↔
      ((d₃).invoke () s).1.isOk = true := by
  rw [success_path, lookup]
  let out := result rp (beforeRead x cx s)
  let ret := Traced.step x.ret out.1 out.2
  let post := match out.1 with
    | .error e => (r e.error ret.2).2
    | .ok _ => ret.2
  change (((Observation.beforeCaller (d₃) s).1.isOk = true ∧ ret.1.isOk = true) ∧
    out.1.isOk = true ∧ true = true ∧ true = true ∧ ((d₃).refill post).1.isOk = true) ↔ _
  unfold Observation.beforeCaller Phases.invoke release
  simp only [next, true_and, and_assoc]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  change _ ↔ ((bindStep (Traced.step x.ret out.1) (fun _ => (d₃).deliver out.1)) out.2).1.isOk = true
  rw [next, pending]
  apply and_congr_right; intro _
  apply and_congr_right; intro ok
  have eq : post = ret.2 := by
    unfold post
    cases h : out.1 <;> simp [h, Except.isOk, Except.toBool] at ok ⊢
  rw [eq]

end SorobanUniversal.Sequence.Observed
#assert_module_standard_axioms
#emit_soroban_theorem_type SorobanUniversal.Sequence.Observed.success_path
#emit_soroban_theorem_type SorobanUniversal.Sequence.Observed.next
#emit_soroban_theorem_type SorobanUniversal.Sequence.Observed.pending
#emit_soroban_theorem_type SorobanUniversal.Sequence.Observed.agrees
