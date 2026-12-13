import Diagnostic

namespace SorobanUniversal.Sequence.Writes
open Dataflow Joined Delivery TraceCells LiveSchedule Represented Correspondence
set_option linter.concreteInstances false

variable {H A R D : Type}

structure Remaining (H A R D : Type) where
  other : Aeneas.Std.U64 → String → Work A R
  invoke : H → Lifecycle.Event Bits (Err D) → BitVec 64 → W H (Log A R) →
    Lifecycle.Reply (Err D) (Visible H (Log A R))
  busy : String → String → String → BitVec 64 → W H (Log A R) →
    Err D × BitVec 64 × Visible H (Log A R)
  lookupTrap : Word → Delivery.Trap D
  badSignature : Delivery.Trap D

def bound (r : Remaining H A R D) : Effects H (Log A R) D where
  diagnostic s bits msg := diagnostic s.rest.1.ptr (r.other bits msg)
  charge phase e s :=
    MeterError.convert (diagnostic s.rest.1.ptr
      (r.other (MeterError.payload ProductionFlow.dirty) MeterError.message)) phase e (get s.rest)
  invoke := r.invoke
  busy := r.busy
  lookupTrap := r.lookupTrap
  badSignature := r.badSignature

def ChargeLaw (r : Remaining H A R D) : Prop :=
  ∀ (w : W H (Log A R)) phase e,
    let result := (bound r).charge phase e w
    result.1 = ⟨MeterError.payload e, none⟩ ∧
    DebugGate.view (unpack result.2) = DebugGate.view (unpack (get w.rest)) ∧
    (e ≠ ProductionFlow.dirty → result.2 = get w.rest)

theorem charge_law (r : Remaining H A R D) : ChargeLaw r := by
  intro w phase e
  simp only [bound, MeterError.convert]
  split
  next h => subst e; exact ⟨rfl, cleanup _ _ _ _ _, fun ne => False.elim (ne rfl)⟩
  next => exact ⟨rfl, rfl, fun _ => rfl⟩

variable (src : srbl_host30.soroban_env_host.vm.fuel_refillable.FuelRefillable Caller)
    (base : ProductionFlow.Methods)
    (ops : Validation.Operations (M H (Log A R)) (Err D))
    [L : srbl_loan.Errors] [F : @srbl_loan.Factory L]
    (check : Validation.Operations (W H (Log A R)) (Err D))
    (trap : Aeneas.Std.core.convert.From (Trap D) (Err D))
    (r : Remaining H A R D)

include check base

theorem guest_checked {K I : Type} (frame : Option Nat) (ctx : Context (W H (Log A R)) (Trap D) (Err D))
    (clean : ∀ r w, fixed (ctx.cleanup r w) = fixed w) (s : M H (Log A R))
    (mk : K → Option I → Caller) (store : K) (inst : I)
    (caller : mk store (some inst) = fuelCaller s .settlement)
    (stack : List Word) (maximum : Nat) (overflow : Trap D) (contract ledger : Nat) :
    ChargeLaw r ∧
    let f := bound r
    let cb := callbackFor f ctx
    let model := reference (inputs f) ctx
    let state := project s
    let out := X3Trampoline.invoke cb mk store inst state stack maximum overflow
    X3Trampoline.resolve cb contract ledger false true false [] ["i64"] = .ok cb ∧
      if stack.length < maximum then
        ∃ actual, Evaluation.evaluate src ops trap (external f ctx.cleanup) frame s = .ok actual ∧
          (actual.1, project actual.2) = model.phases.invoke () state ∧
          match actual.1 with
          | .ok w => out = (Except.ok (), project actual.2, stack ++ [w]) ∧
            ∃ n, SorobanLean.Host.LedgerContext.getLedgerSequence (model.ledger (Traced.atRead model state)) = .ok n ∧
              w = SorobanLean.Host.Value.fromU32 n
          | .error e => out = (Except.error e, project actual.2, stack)
      else out = (Except.error overflow, state, stack) :=
  ⟨charge_law r, guest src base ops check trap (bound r) frame ctx clean s mk store inst
    caller stack maximum overflow contract ledger⟩

end SorobanUniversal.Sequence.Writes
#assert_module_standard_axioms
#emit_soroban_theorem_type SorobanUniversal.Sequence.Writes.charge_law
#emit_soroban_theorem_type SorobanUniversal.Sequence.Writes.guest_checked
