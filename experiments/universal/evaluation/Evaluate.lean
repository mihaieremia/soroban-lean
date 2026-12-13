import Correspondence

namespace SorobanUniversal.Sequence.Evaluation
open Aeneas Aeneas.Std srbl_host30 ProductionFlow Metered LiveSchedule CallerFuel
open soroban_env_host.vm.fuel_refillable
open Represented Joined Delivery Correspondence
set_option linter.concreteInstances false

local instance : StoreProjection := DisabledMeter.projection
variable {S H D E A B : Type}

abbrev Eval (S E A : Type) := S → Result (Except E A × S)

def debit (src : FuelRefillable C) (x : Conversion S E) (phase : Phase) :
    Eval (Machine S) E Unit := fun s => do
  let c := fuelCaller s phase
  let r := (project s).rest.1
  let out ← Runtime.execute src c c.ctx.store.data phase
  let budget ← mutate s.budgets (ptr s) r.fuel r.disabled phase
  let t := {s with caller := put s.caller (counter out.2), budgets := budget}
  match out.1 with
  | .Ok _ => Result.ok (.ok (), t)
  | .Err e =>
    let (fault, u) := x phase e t
    Result.ok (.error fault, u)

theorem debit_eq (src : FuelRefillable C) (base : Methods) (x : Conversion S E) (phase : Phase)
    (s : Machine S) :
    debit src x phase s = Result.ok (measure x phase s) := by
  obtain ⟨exec, write, _, _, commit⟩ := extracted src base x s phase
  unfold debit
  dsimp only
  rw [exec, write, commit]
  simp only [bind_ok]
  cases (outcome (load s.budgets (ptr s) (project s).rest.1.fuel (project s).rest.1.disabled phase) phase).1 <;> rfl

def decode : core.result.Result U64 (Err D) → Except (Err D) Bits
  | .Ok w => .ok (SorobanLean.Host.Value.major w.bv)
  | .Err e => .error e

def fetch (r : Reporter S D) : Eval (Machine S) (Trap D) (Except (Err D) Bits) := fun s => do
  let out ← @srbl_Body.getter callerModel (getterTypes S D)
    (@HostGetter.access (getterTypes S D) (fun m => (read r m).1)) s (some s.caller)
  let t := restore s (read r s).2
  Result.ok (.ok (decode out.1), {t with caller := (out.2.1.getD t.caller)})

theorem fetch_eq (r : Reporter S D) (s : Machine S) :
    fetch r s = Result.ok (getter r s) := by
  have g := @HostGetter.getter_correct (getterTypes S D) callerModel
    (fun m => (read r m).1) s (some s.caller)
  have hc : (restore s (read r s).2).caller = s.caller := (getter_frame r s).2.2.1
  unfold fetch getter
  simp only [g, bind_ok, Option.getD_some]
  rw [← hc]
  simp only [HostGetter.outcome]
  cases (read r s).1 <;> simp [decode, Except.map, SorobanLean.Host.Value.fromU32]

def traced (site : Traced.Site S E A) (a : A) : Eval S E Unit := fun s =>
  match TraceFlow.invoke TraceFlow.extracted (site.disable s) (site.hook s) site.event
      (fun t => (site.call a t).swap) s with
  | none => .fail .panic
  | some out => .ok out.swap

theorem traced_eq (site : Traced.Site S E A) (a : A) (s : S) :
    traced site a s = Result.ok (Traced.step site a s) := by
  rw [traced, Traced.extracted_step]
  rfl

def augment (v : Except (Err D) Bits) : Eval (Machine S) (Trap D) (Except (Err D) Bits) := fun s => do
  let r ← srbl_failure.augment s (Bridge.packed v)
  Result.ok (.ok (decode r), s)

theorem augment_eq (v : Except (Err D) Bits) (s : Machine S) :
    augment v s = .ok (.ok v, s) := by
  cases v <;> simp [augment, Failure.augment_identity, bind_ok, Bridge.packed, decode, SorobanLean.Host.Value.fromU32]

open srbl_Wire.soroban_env_common.num.U32Val.Insts.Soroban_env_hostVmDispatchRelativeObjectConversion
open SorobanLean.Host.Value

def wire (ops : Validation.Operations (Machine S) (Err D))
    (trap : core.convert.From (Trap D) (Err D)) (n : Bits) : Eval (Machine S) (Trap D) Word := fun s => do
  let checked ← Validation.validate ops ⟨fromU32 n⟩ s
  match checked with
  | .Err e => Result.ok (.error (TraceCells.wrapError e), s)
  | .Ok v =>
    let w ← marshal_relative_from_self trap v s
    match w with
    | .Err e => Result.ok (.error e, s)
    | .Ok (.I64 bits) => Result.ok (.ok bits.bv, s)
    | .Ok _ => .fail .panic

theorem wire_eq (ops : Validation.Operations (Machine S) (Err D))
    (trap : core.convert.From (Trap D) (Err D)) (n : Bits) (s : Machine S) :
    wire ops trap n s = .ok (.ok (fromU32 n), s) := by
  unfold wire
  rw [Validation.validated, bind_ok]
  have hw := @SequenceResult.marshal (getterTypes S D) (Trap D) trap s ⟨n⟩
  simp only [hw, bind_ok]

variable [L : srbl_loan.Errors] [F : @srbl_loan.Factory L]

def lookup : Eval (Machine S) (Trap D) Unit := fun s => do
  let pair ← @srbl_loan.soroban_env_common.vmcaller_env.VmCaller.try_mut
    callerModel L F (Machine S) (some s.caller)
  match pair.1 with
  | .Err _ => .fail .panic
  | .Ok _ => Result.ok (.ok (), s)

theorem lookup_eq (s : Machine S) :
    lookup (D := D) s = Result.ok (loaned s) := by
  unfold lookup
  rw [@CallerProof.try_some callerModel (getterTypes S D) L F s.caller, bind_ok]
  rfl

end SorobanUniversal.Sequence.Evaluation
#assert_module_standard_axioms
#emit_soroban_theorem_type SorobanUniversal.Sequence.Evaluation.debit_eq
#emit_soroban_theorem_type SorobanUniversal.Sequence.Evaluation.fetch_eq
#emit_soroban_theorem_type SorobanUniversal.Sequence.Evaluation.traced_eq
#emit_soroban_theorem_type SorobanUniversal.Sequence.Evaluation.augment_eq
#emit_soroban_theorem_type SorobanUniversal.Sequence.Evaluation.wire_eq
#emit_soroban_theorem_type SorobanUniversal.Sequence.Evaluation.lookup_eq
