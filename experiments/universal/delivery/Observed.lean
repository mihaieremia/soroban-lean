import Installed
import Prefix

namespace SorobanUniversal.Sequence.Observed
open CallerSelect Joined Bridge Delivery LiveSchedule srbl_Body srbl_loan
set_option linter.concreteInstances false

variable {S D : Type} [C : CallerModel] [L : Errors] [F : @Factory L]

def enabled {P E A : Type} (x : Traced.Site P E A) (s : P) :=
  decide (x.disable s ≠ .yes ∧ x.hook s = .yes)

omit C L F in
theorem inactive {P E A : Type} (x : Traced.Site P E A) (a : A) (s : P)
    (h : enabled x s = false) : (Traced.step x a s).1.isOk = true := by
  simp only [enabled, decide_eq_false_iff_not] at h
  simp only [Traced.step, ite_eq_right h]
  rfl

variable (ops : Validation.Operations (World S) (Err D))
    (trap : Aeneas.Std.core.convert.From (Trap D) (Err D))
    (rp : Report (Resources × S) (Err D)) (p : Getter (World S) (Trap D) (Err D))
    (x : Traced.Sites (World S) (Trap D) D) (cx : Convert S (Trap D))
    (r : Raise (World S) D) (token : World S → C.value) (s : World S)

def actual := install (Checked.phases ops trap
  (Traced.traced x (Metered.production (LiveSchedule.access cx) (prod r token p)))) rp

def beforeRead (x : Traced.Sites (World S) (Trap D) D) (cx : Convert S (Trap D)) (s : World S) :=
  let enter := Traced.step x.entry () s
  let refund := Metered.step (LiveSchedule.access cx) .settlement enter.2
  (Metered.step (LiveSchedule.access cx) .dispatch refund.2).2

def result (rp : Report (Resources × S) (Err D)) (s : World S) :=
  let out := Bridge.read rp s
  (out.1.map (fun li => li.sequence_number.bv), out.2)

def later (rp : Report (Resources × S) (Err D)) (x : Traced.Sites (World S) (Trap D) D)
    (cx : Convert S (Trap D)) (r : Raise (World S) D) (s : World S) : Inputs :=
  let out := result rp (beforeRead x cx s)
  let ret := Traced.step x.ret out.1 out.2
  let next := match out.1 with
    | .error e => (r e.error ret.2).2
    | .ok _ => ret.2
  fun
    | .entryTracing => enabled x.entry s
    | .exitTracing => enabled x.ret out.2
    | .getterOk | .augmentedOk => out.1.isOk
    | .exitOk => ret.1.isOk
    | .refillOk => (Metered.step (LiveSchedule.access cx) .replenish next).1.isOk
    | _ => true

def guards := Observation.observe (actual ops trap rp p x cx r token) s (later rp x cx r s)

theorem wrap :
    CallerFlow.Step.wrap ∈ (execute (guards ops trap rp p x cx r token s) Projected.program).1 ↔
      (Observation.beforeCaller (actual ops trap rp p x cx r token) s).1.isOk = true :=
  Observation.reached _ _ _ (inactive x.entry () s)

theorem lookup :
    CallerFlow.Step.lookup ∈ (execute (guards ops trap rp p x cx r token s) Projected.program).1 ↔
      (Observation.beforeCaller (actual ops trap rp p x cx r token) s).1.isOk = true ∧
      let out := result rp (beforeRead x cx s)
      (Traced.step x.ret out.1 out.2).1.isOk = true := by
  rw [← wrap, CallerSelect.lookup, construction]
  let out := result rp (beforeRead x cx s)
  have h := inactive x.ret out.1 out.2
  generalize he : constructed (guards ops trap rp p x cx r token s) = ok
  unfold reaches
  rw [he]
  change (ok && (!enabled x.ret out.2 || (Traced.step x.ret out.1 out.2).1.isOk) &&
    (!out.1.isOk || (true && true))) = true ↔ _
  simp only [Bool.and_true, Bool.or_true, Bool.and_eq_true, Bool.or_eq_true]
  exact and_congr_right (fun _ => ⟨fun z => z.elim (fun f => h (by simpa using f)) id, Or.inr⟩)

theorem loan_at_lookup
    (hit : CallerFlow.Step.lookup ∈ (execute (guards ops trap rp p x cx r token s) Projected.program).1) :
    let host := beforeRead x cx s
    let caller := token host
    @CallerProof.shadow C (types (Resources × S) (Err D)) L F
        (@HostGetter.access (types (Resources × S) (Err D)) (fun t => (Bridge.read rp t).1))
        host caller (execute (guards ops trap rp p x cx r token s) Projected.program).1 =
      some (.ok (@HostGetter.outcome (types (Resources × S) (Err D)) (Bridge.read rp host).1, .Ok caller, CallerProof.restore caller)) :=
  @CallerSelect.initialized C (types (Resources × S) (Err D)) L F
    (fun t => (Bridge.read rp t).1) _ _ _ ((CallerSelect.lookup _).mp hit)

end SorobanUniversal.Sequence.Observed
#assert_module_standard_axioms
#emit_soroban_theorem_type SorobanUniversal.Sequence.Observed.inactive
#emit_soroban_theorem_type SorobanUniversal.Sequence.Observed.wrap
#emit_soroban_theorem_type SorobanUniversal.Sequence.Observed.lookup
#emit_soroban_theorem_type SorobanUniversal.Sequence.Observed.loan_at_lookup
