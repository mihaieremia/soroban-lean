import Pack

namespace SorobanUniversal.Sequence.MeterError
open Aeneas Aeneas.Std srbl_host30 ProductionFlow Metered LiveSchedule CallerFuel
open soroban_env_host.vm.fuel_refillable
open Represented Joined Delivery TraceCells Correspondence
variable {S H D : Type}

def payload (e : Xdr) : U64 := ⟨BitVec.ofNat 64 (e.2 * 4294967296 + e.1 * 256 + 3)⟩
def message := "VM fuel must be clean before we supply to it"

def convert (h : Escalation.Hooks S) (_ : Phase) (e : Xdr) (s : S) : Err D × S :=
  if e = dirty then Escalation.construct h (payload dirty) message s
  else (⟨payload e, none⟩, s)

def trapped (h : Escalation.Hooks S) (p : Phase) (e : Xdr) (s : S) : Trap D × S :=
  let out := convert h p e s
  (wrapError out.1, out.2)

theorem direct (T D : Type) (h : Escalation.Hooks S) (p : Phase) (k : Cause) (s : S) :
    native T D k = .ok (convert (D := D) h p (key k) s).1 ∧
    trapped (D := D) h p (key k) s = (wrapError ⟨word k, none⟩, s) := by
  rw [packed]
  cases k <;> exact ⟨rfl, rfl⟩

theorem dirty_word :
    NativeMeter.soroban_env_common.error.Error.from_type_and_code .WasmVm .InternalError =
      .ok (payload dirty) := by
  simp only [NativeMeter.soroban_env_common.error.Error.from_type_and_code,
    NativeMeter.soroban_env_common.error.Error.from_major_minor,
    NativeMeter.soroban_env_common.val.Val.from_major_minor_and_tag,
    NativeMeter.soroban_env_common.val.Val.from_body_and_tag, NativeMeter.soroban_env_common.val.TAG_BITS,
    NativeMeter.soroban_env_common.val.MINOR_BITS, lift, bind_ok, HShiftLeft.hShiftLeft,
    UScalar.shiftLeft_UScalar, UScalar.shiftLeft, UScalar.ofNatCore_val_eq,
    UScalarTy.U64_numBits_eq, Nat.reduceLT, ite_true]
  rfl

theorem dirty_call {R : Type} (handle : S → U64 → Str → Slice U64 → Result R) (s : S)
    (out : R)
    (called : handle s (payload dirty) (toStr message) (Array.to_slice (Std.Array.empty U64)) =
      .ok out) :
    NativeMeter.invoke handle s = .ok out := by
  simp only [NativeMeter.invoke, NativeMeter.forward, dirty_word, lift, bind_ok]
  change (do let ans ← handle s (payload dirty) (toStr message)
              (Array.to_slice (Std.Array.empty U64))
             Result.ok ans) = _
  rw [called]
  exact bind_ok _ _

theorem diagnostics (D : Type) (h : Escalation.Hooks S) (s : S) :
    let a := Escalation.adapt h (payload dirty) message
    let out := convert (D := D) h .replenish dirty s
    Failure.Diagnostic.run (D := D) a Failure.Diagnostic.build Failure.Diagnostic.push () (payload dirty) s =
      .ok (out.1, (Escalation.effect h (payload dirty) message s).1, out.2) ∧
    trapped (D := D) h .replenish dirty s =
      (wrapError ⟨30064771331#u64, none⟩, out.2) := by
  exact ⟨Escalation.extracted _ _ _ _, rfl⟩

theorem related (x : Escalation.Hooks (M H S)) (y : Escalation.Hooks (Dataflow.W H S))
    (sim : Escalation.Compatible project x y) (i : Dataflow.Dependencies H S D)
    (p : Phase) (e : Xdr) (s : M H S) :
    ((trapped x p e s).1, project (trapped (D := D) x p e s).2) =
      Dataflow.convert ({i with convert := convert y} : Dataflow.Dependencies H S D).inputs p e (project s) := by
  change ((trapped x p e s).1, project (trapped (D := D) x p e s).2) = trapped (D := D) y p e (project s)
  by_cases eq : e = dirty
  · simp only [trapped, convert, eq, ↓reduceIte, Escalation.construct]
    exact congrArg (fun t => (wrapError (D := D) ⟨payload dirty, none⟩, t))
      (congrArg Prod.snd (Escalation.effect_map sim (payload dirty) message s))
  · simp only [trapped, convert, eq, ↓reduceIte]

def output (p : Phase) (s : Machine S) :=
  let r := (project s).rest.1
  outcome (load s.budgets (ptr s) r.fuel r.disabled p) p

theorem debit_error (src : FuelRefillable C) (base : Methods) (h : Escalation.Hooks (Machine S))
    (p : Phase) (s : Machine S) (e : Xdr) (bad : (output p s).1 = .Err e) :
    let next := commit s (output p s)
    let exec := Evaluation.debit src (trapped (D := D) h) p s
    (∃ k, e = key k ∧ exec = .ok (.error (wrapError ⟨word k, none⟩), next)) ∨
    (p = .replenish ∧ counter s.caller ≠ ProductionMeter.zero ∧ e = dirty ∧
      exec = .ok (.error (wrapError ⟨payload dirty, none⟩),
        (Escalation.effect h (payload dirty) message next).2)) := by
  have known := domain (load s.budgets (ptr s) (project s).rest.1.fuel
      (project s).rest.1.disabled p).budget (counter s.caller) (on s.caller) p e bad
  dsimp only
  rw [Evaluation.debit_eq src base]
  unfold Represented.measure
  unfold output at *
  dsimp only at *
  rw [bad]
  rcases known with ⟨k, rfl⟩ | ⟨rfl, dirtyFuel, rfl⟩
  · refine .inl ⟨k, rfl, ?_⟩
    dsimp only
    rw [(direct Unit D h p k _).2]
  · exact .inr ⟨rfl, dirtyFuel, rfl, rfl⟩

end SorobanUniversal.Sequence.MeterError
#assert_module_standard_axioms
#emit_soroban_theorem_type SorobanUniversal.Sequence.MeterError.direct
#emit_soroban_theorem_type SorobanUniversal.Sequence.MeterError.dirty_word
#emit_soroban_theorem_type SorobanUniversal.Sequence.MeterError.dirty_call
#emit_soroban_theorem_type SorobanUniversal.Sequence.MeterError.diagnostics
#emit_soroban_theorem_type SorobanUniversal.Sequence.MeterError.related
#emit_soroban_theorem_type SorobanUniversal.Sequence.MeterError.debit_error
