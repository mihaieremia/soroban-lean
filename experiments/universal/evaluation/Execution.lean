import Evaluate

namespace SorobanUniversal.Sequence.Evaluation
open Aeneas Aeneas.Std srbl_host30 ProductionFlow Metered LiveSchedule CallerFuel
open soroban_env_host.vm.fuel_refillable
open Represented Joined Delivery Correspondence
set_option linter.concreteInstances false

variable {S H D E A B : Type}

def pureStep (k : Step S E A) : Eval S E A := fun s => .ok (k s)
def chain (first : Eval S E A) (next : A → Eval S E B) : Eval S E B := fun s => do
  let out ← first s
  match out.1 with
  | .error e => Result.ok (.error e, out.2)
  | .ok a => next a out.2

theorem chain_eq (k : Step S E A) (f : A → Step S E B) :
    chain (pureStep k) (fun a => pureStep (f a)) = pureStep (bindStep k f) := by
  funext s
  simp only [chain, pureStep, bindStep, bind_ok]
  cases k s with
  | mk r t => cases r <;> rfl

variable [L : srbl_loan.Errors] [F : @srbl_loan.Factory L]
    (src : FuelRefillable C) (base : Methods)
    (ops : Validation.Operations (M H S) (Err D)) (trap : core.convert.From (Trap D) (Err D))
    (x : External H S D) (frame : Option Nat)

def route (e : Err D) : Step (M H S) (Trap D) (Trap D) := fun s =>
  let (h, t) := x.escalate e.error s
  let box : Sigma (Payload D) := ⟨(), h⟩
  (.ok (TrapTransport.reason (TrapTransport.route frame box)), t)

omit L F in
theorem route_eq (e : Err D) : route x frame e = escalate x.escalate e :=
  funext fun s => (Delivery.payload x.escalate e s frame).1.symm

def finish (pending : Except (Trap D) Word) : Eval (M H S) (Trap D) Word :=
  chain lookup fun _ => chain (debit src x.chargeError .replenish) fun _ => pureStep (stop pending)

def send : Except (Err D) Bits → Eval (M H S) (Trap D) Word
  | .error e => chain (pureStep (route x frame e)) fun t => finish src x (.error t)
  | .ok n => chain (wire ops trap n) fun w => finish src x (.ok w)

def raw : Eval (M H S) (Trap D) Word :=
  chain (traced x.sites.entry ()) fun _ =>
  chain (debit src x.chargeError .settlement) fun _ =>
  chain (debit src x.chargeError .dispatch) fun _ =>
  chain (fetch x.report) fun body =>
  chain (traced x.sites.ret body) fun _ =>
  chain (augment body) (send src ops trap x frame)

def evaluate : Eval (M H S) (Trap D) Word := fun s => do
  let out ← raw src ops trap x frame s
  Result.ok (out.1, x.cleanup out.1 out.2)

local notation "cb" => callback x.report x.sites x.chargeError x.escalate x.cleanup

include base

theorem finish_eq (pending : Except (Trap D) Word) :
    finish src x pending = pureStep ((cb).settle pending) := by
  have hm : debit src x.chargeError .replenish = pureStep (measure x.chargeError .replenish) :=
    funext (debit_eq src base _ _)
  have hl : lookup = pureStep (loaned (S := TraceCells.Cells H × S) (D := D)) := funext lookup_eq
  unfold finish
  rw [hl, hm]
  simp only [chain_eq]
  rfl

theorem send_eq (body : Except (Err D) Bits) :
    send src ops trap x frame body = pureStep ((cb).deliver body) := by
  cases body with
  | error e =>
    simp only [send, route_eq, finish_eq src base x, chain_eq]
    rfl
  | ok n =>
    have hw : wire ops trap n = pureStep (stop (.ok (SorobanLean.Host.Value.fromU32 n))) :=
      funext (wire_eq ops trap n)
    simp only [send, hw, finish_eq src base x, chain_eq]
    rfl

theorem total (s : M H S) :
    evaluate src ops trap x frame s = Result.ok (machine x s) := by
  have hm : ∀ phase, debit src x.chargeError phase = pureStep (measure x.chargeError phase) :=
    fun p => funext (debit_eq src base _ p)
  have ht {A : Type} (site : Traced.Site (M H S) (Trap D) A) (a : A) :
      traced site a = pureStep (Traced.step site a) := funext (traced_eq _ _)
  have hb : fetch x.report = pureStep (getter x.report) := funext (fetch_eq _)
  have hu (v : Except (Err D) Bits) :
      augment v = pureStep (stop (S := M H S) (.ok v)) := funext (augment_eq v)
  simp only [evaluate, raw, hm, ht, hb, hu, funext (send_eq src base ops trap x frame), chain_eq]
  simp only [pureStep, bind_ok]
  rfl

end SorobanUniversal.Sequence.Evaluation
#assert_module_standard_axioms
#emit_soroban_theorem_type SorobanUniversal.Sequence.Evaluation.chain_eq
#emit_soroban_theorem_type SorobanUniversal.Sequence.Evaluation.finish_eq
#emit_soroban_theorem_type SorobanUniversal.Sequence.Evaluation.send_eq
#emit_soroban_theorem_type SorobanUniversal.Sequence.Evaluation.total
#emit_soroban_theorem_type SorobanUniversal.Sequence.Evaluation.route_eq
