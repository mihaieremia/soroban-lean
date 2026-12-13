import Simulation
import PathProof

namespace SorobanUniversal.Observation
open CallerSelect
variable {S E H A R : Type} (d : Phases S E H Unit A R)

/-- Later fields are immaterial when an earlier probe fails. Each observation
    uses the state produced by its predecessor, including trace effects. -/
def observe (s : S) (later : Inputs) : Inputs :=
  let enter := d.enter () s
  let refund := d.returnFuel enter.2
  let charge := d.charge refund.2
  fun
  | .entryOk => enter.1.isOk
  | .refundOk => refund.1.isOk
  | .chargeOk => charge.1.isOk
  | k => later k

def beforeCaller : Step S E Unit :=
  bindStep (d.enter ()) fun _ => bindStep d.returnFuel fun _ => d.charge

variable (s : S) (later : Inputs)
    (gate : later .entryTracing = false → (d.enter () s).1.isOk = true)
include gate

theorem reached :
    CallerFlow.Step.wrap ∈ (execute (observe d s later) Projected.program).1 ↔
      (beforeCaller d s).1.isOk = true := by
  rw [construction]
  simp only [constructed, observe, beforeCaller, bindStep]
  cases he : d.enter () s with
  | mk r u =>
    rw [he] at gate
    cases r with
    | error =>
      have : later .entryTracing = true := by cases h : later .entryTracing <;> simp_all [Except.isOk, Except.toBool]
      simp [this, Except.isOk, Except.toBool]
    | ok =>
      cases hf : d.returnFuel u with
      | mk res v => cases res <;> simp [hf, Except.isOk, Except.toBool]

theorem failed (e : E) (t : S) (h : beforeCaller d s = (.error e, t)) :
    let path := execute (observe d s later) Projected.program
    path.1 = [] ∧ path.2 ∈ [Exit.entryFailure, .refundFailure, .chargeFailure] ∧
    d.invoke () s = (.error e, d.cleanup (.error e) t) := by
  have no := (reached d s later gate).not.mpr (by rw [h]; intro absurd; contradiction)
  rw [selected] at no ⊢
  constructor
  · unfold expected at *
    split_ifs at * <;> simp_all [construct, finish, CallerSelect.access]
  constructor
  · unfold expected at *
    split_ifs at * <;> simp_all [construct, finish, CallerSelect.access]
  · unfold beforeCaller bindStep at h
    unfold Phases.invoke release bindStep
    split at h <;> simp_all
    split at h <;> simp_all

end SorobanUniversal.Observation
#assert_module_standard_axioms
#emit_soroban_theorem_type SorobanUniversal.Observation.reached
#emit_soroban_theorem_type SorobanUniversal.Observation.failed
