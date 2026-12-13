import Typed
import Trampoline

namespace SorobanUniversal.Sequence.Writes
open Dataflow Joined Delivery TraceCells LiveSchedule Represented Correspondence
set_option linter.concreteInstances false

variable {H S D : Type}
variable (src : srbl_host30.soroban_env_host.vm.fuel_refillable.FuelRefillable Caller)
    (base : ProductionFlow.Methods)
    (ops : Validation.Operations (M H S) (Err D))
    [L : srbl_loan.Errors] [F : @srbl_loan.Factory L]
    (check : Validation.Operations (W H S) (Err D))
    (trap : Aeneas.Std.core.convert.From (Trap D) (Err D))
    (f : Effects H S D)

def callbackFor (ctx : Context (W H S) (Trap D) (Err D)) (c : Caller) :=
  runtime (inputs f) c ctx.cleanup

include check base

theorem guest {K I : Type} (frame : Option Nat) (ctx : Context (W H S) (Trap D) (Err D))
    (clean : ∀ r w, fixed (ctx.cleanup r w) = fixed w) (s : M H S)
    (mk : K → Option I → Caller) (store : K) (inst : I)
    (caller : mk store (some inst) = fuelCaller s .settlement)
    (stack : List Word) (maximum : Nat) (overflow : Trap D) (contract ledger : Nat) :
    let cb := callbackFor f ctx
    let model := reference (inputs f) ctx
    let state := project s
    let out := X3Trampoline.invoke cb mk store inst state stack maximum overflow
    X3Trampoline.resolve cb contract ledger false true false [] ["i64"] = .ok cb ∧
      if stack.length < maximum then
        ∃ actual, Evaluation.evaluate src ops trap (external f ctx.cleanup) frame s = .ok actual ∧
          (actual.1, project actual.2) = model.phases.invoke () state ∧
          match actual.1 with
          | .ok w => out = (.ok (), project actual.2, stack ++ [w]) ∧
            ∃ n, SorobanLean.Host.LedgerContext.getLedgerSequence (model.ledger (Traced.atRead model state)) = .ok n ∧
              w = SorobanLean.Host.Value.fromU32 n
          | .error e => out = (.error e, project actual.2, stack)
      else out = (.error overflow, state, stack) := by
  intro cb model state out
  refine ⟨X3Trampoline.linked .., ?_⟩
  split
  next room =>
    obtain ⟨a, ev, sim, val⟩ := typed src base ops check trap f frame ctx clean s
    refine ⟨a, ev, sim, ?_⟩
    have link : cb (mk store (some inst)) state = (a.1, project a.2) := by
      rw [caller]
      rw [Evaluation.total src base ops trap _ frame] at ev
      rw [← Aeneas.Std.Result.ok_injective ev]
      let p := model.phases
      exact (Correspondence.dispatch check trap _ _ p (related f p clean) s).symm
    cases h : a.1 with
    | ok word =>
      rw [h] at link
      exact ⟨X3Trampoline.success _ _ _ _ _ _ _ _ _ _ room link, val word h⟩
    | error err =>
      rw [h] at link
      exact X3Trampoline.trap _ _ _ _ _ _ _ _ _ _ room link
  next full => exact X3Trampoline.full _ _ _ _ _ _ _ _ (Nat.le_of_not_lt full)

end SorobanUniversal.Sequence.Writes
#assert_module_standard_axioms
#emit_soroban_theorem_type SorobanUniversal.Sequence.Writes.guest
