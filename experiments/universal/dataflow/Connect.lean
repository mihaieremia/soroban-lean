import Data
import OperandProof

namespace SorobanUniversal.Sequence.Dataflow
open Joined Delivery LiveSchedule TraceCells SorobanLean.Host
variable {H S D : Type} (i : Inputs H S D)

def refill (pending : Except (Trap D) Word) : Step (W H S) (Trap D) Word :=
  bindStep (Metered.step (access (convert i)) .replenish) fun _ => stop pending

theorem refill_eq (c : Caller) (pending : Except (Trap D) Word) (s : W H S) :
    CallbackOperands.deliver (ops i) () (some c) pending s = refill i pending s := by
  simp only [CallbackOperands.deliver, ops, transfer, refill, bindStep, charge, stop]
  cases meter i .replenish s with
  | mk res t => cases res <;> rfl

def process (body : Except (Err D) Bits) : Step (W H S) (Trap D) Word :=
  match body with
  | .error e => bindStep (escalate i.raise e) fun t => refill i (.error t)
  | .ok n => refill i (.ok (Value.fromU32 n))

theorem process_eq (c : Caller) (body : Except (Err D) Bits) (s : W H S) :
    CallbackOperands.process (ops i) () (some c) (body.map Value.fromU32) s =
      process i body s := by
  cases body with
  | error e => exact refill_eq i c (.error (wrapError (i.raise e.error s).1)) _
  | ok n => exact refill_eq i c (.ok (Value.fromU32 n)) _

def postGetter (body : Except (Err D) Bits) :=
  bindStep (Traced.step (site (helper i.hooks)) (some body)) fun _ => process i body

theorem post_eq (c : Caller) (body : Except (Err D) Bits) (s : W H S) :
    CallbackOperands.afterGetter (ops i) () (some c) (body.map Value.fromU32) s =
      postGetter i body s := by
  unfold CallbackOperands.afterGetter postGetter bindStep
  rw [trace]
  simp only [process_eq]
  simp only [ops, roundtrip]
  cases test s <;> cases notify i (some body) s with
  | mk res t => cases res <;> rfl

def after (s : W H S) :=
  let out := Observed.result i.report s
  postGetter i out.1 out.2

def charged := bindStep (Metered.step (access (convert i)) .dispatch) fun _ => after i
def start := bindStep (Metered.step (access (convert i)) .settlement) fun _ => charged i

theorem start_eq (c : Caller) (s : W H S) :
    CallbackOperands.afterEntry (ops i) () c s = start i s := by
  unfold CallbackOperands.afterEntry
  simp only [start, charged, bindStep, charge]
  simp only [ops, transfer]
  cases meter i .settlement s with
  | mk r t =>
    cases r with
    | error => rfl
    | ok =>
      simp only [Except.mapError]
      cases meter i .dispatch t with
      | mk res u =>
        cases res with
        | error => rfl
        | ok => exact post_eq i _ _ _

def beginCall := bindStep (Traced.step (site (helper i.hooks)) none) fun _ => start i

theorem normal_eq (c : Caller) (s : W H S) :
    CallbackOperands.normal (ops i) c s = beginCall i s := by
  unfold CallbackOperands.normal beginCall bindStep
  rw [trace]
  have hs := funext (start_eq i c)
  unfold ops at hs
  simp only [ops, hs]
  by_cases en : test s = true
  · simp only [en, ite_true]
    cases notify i none s with
    | mk res t => cases res <;> rfl
  · simp only [ite_eq_right en]

theorem run (c : Caller) (s : W H S) :
    (CallbackOperands.generated (ops i) c s).result = beginCall i s :=
  (CallbackOperands.result_eq _ _ _).trans (normal_eq i c s)

open srbl_Body srbl_loan
set_option linter.concreteInstances false

variable [C : CallerModel] [L : Errors] [F : @Factory L]
    (check : Validation.Operations (W H S) (Err D))
    (trap : Aeneas.Std.core.convert.From (Trap D) (Err D))
    (p : Getter (W H S) (Trap D) (Err D)) (token : W H S → C.value)

def scheduled := Observed.actual check trap i.report p (hooks i.hooks).sites (convert i) i.raise token

local notation "d₃" => scheduled i check trap p token

theorem tail (body : Except (Err D) Bits) (s : W H S) :
    (d₃).deliver body s = process i body s := by
  cases body <;> rfl

set_option maxHeartbeats 500000 in
theorem body_eq (s : W H S) :
    (bindStep ((d₃).admit ()) fun arg =>
      bindStep ((d₃).body arg) fun body =>
      bindStep ((d₃).traceReturn body) fun _ =>
      bindStep ((d₃).augment body) (d₃).deliver) s = after i s := by
  let out := Observed.result i.report s
  have hb : (d₃).body () s = (.ok out.1, out.2) := rfl
  have ha : (d₃).admit () s = (.ok (), s) := rfl
  have hu : ∀ a t, (d₃).augment a t = (.ok a, t) := fun _ _ => rfl
  have ht : ∀ a, (d₃).traceReturn a = Traced.step (site (helper i.hooks)) (some a) := fun _ => rfl
  change _ = postGetter i out.1 out.2
  simp only [postGetter, bindStep, ha, hb, hu, ht, tail i check trap p token]

theorem result (c : Caller) :
    (d₃).invoke () = release p.cleanup (fun s => (CallbackOperands.generated (ops i) c s).result) := by
  rw [funext (run i c)]
  unfold Phases.invoke
  rw [funext (body_eq i check trap p token)]
  rfl

end SorobanUniversal.Sequence.Dataflow
#assert_module_standard_axioms
#emit_soroban_theorem_type SorobanUniversal.Sequence.Dataflow.refill_eq
#emit_soroban_theorem_type SorobanUniversal.Sequence.Dataflow.process_eq
#emit_soroban_theorem_type SorobanUniversal.Sequence.Dataflow.post_eq
#emit_soroban_theorem_type SorobanUniversal.Sequence.Dataflow.start_eq
#emit_soroban_theorem_type SorobanUniversal.Sequence.Dataflow.normal_eq
#emit_soroban_theorem_type SorobanUniversal.Sequence.Dataflow.run
#emit_soroban_theorem_type SorobanUniversal.Sequence.Dataflow.tail
#emit_soroban_theorem_type SorobanUniversal.Sequence.Dataflow.body_eq
#emit_soroban_theorem_type SorobanUniversal.Sequence.Dataflow.result
