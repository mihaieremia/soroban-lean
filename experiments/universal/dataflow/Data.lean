import Observed
import Linked
import Normal
import Hook

namespace SorobanUniversal.Sequence.Dataflow
open Joined Delivery LiveSchedule TraceCells SorobanLean.Host
open CallbackOperands (Ops)
variable {S H D : Type}

abbrev W (H S : Type) := TraceCells.Host H S
abbrev Caller := CallerFuel.C
abbrev ReadReport (H S D : Type) := Bridge.Report (Resources × Cells H × S) (Err D)
abbrev ChargeError (H S D : Type) := Convert (Cells H × S) (Err D)

/-- The root Host is projected into the state. Host handle accounting
    and drops are separate obligations at this boundary. -/
structure Inputs (H S D : Type) where
  report : ReadReport H S D
  hooks : Methods H S D
  convert : ChargeError H S D
  raise : Raise (W H S) D
  lookupTrap : Word → Trap D
  badSignature : Trap D

variable (i : Inputs H S D)
def convert : Convert (Cells H × S) (Trap D) := fun phase err s =>
  let out := i.convert phase err s
  (wrapError out.1, out.2)

def test (s : W H S) :=
  decide (first (fields s) ≠ .yes ∧ second (fields s) = .yes)

def notify (req : Request D) (s : W H S) : Except (Err D) Unit × W H S :=
  let c := fields s
  let out := match req with
    | none => Lifecycle.traceCall (held i.hooks) "get_ledger_sequence" [] c.hookFlag c.hook s
    | some r => Lifecycle.traceReturn (held i.hooks) "get_ledger_sequence" r c.hookFlag c.hook s
  (out.1, withFlag out.2.2 out.2.1)

def meter (phase : Metered.Phase) := Metered.step (access i.convert) phase

def transfer (phase : Metered.Phase) (c : Caller) (s : W H S) :=
  let t := meter i phase s
  (t.1, CallerFuel.put c t.2.rest.1.fuel, t.2)

def ops : Ops (W H S) Unit Caller (Err D) (Trap D) where
  data _ s := ((), s)
  clone h s := (h, s)
  tracing_enabled _ s := (test s, s)
  trace_env_call _ _ _ := notify i none
  return_fuel_to_host c _ := transfer i .settlement c
  charge_budget _ _ _ := meter i .dispatch
  get_ledger_sequence _ caller s :=
    let out := Observed.result i.report s
    (out.1.map Value.fromU32, caller, out.2)
  trace_env_ret _ _ result := notify i (some (result.map Value.major))
  augment_err_result _ result s := (result, s)
  check_env_arg v _ s := (.ok v, s)
  marshal_relative_from_self v _ s := (.ok (.i64 v), s)
  code e := e.error.bv
  error _ code _ _ := i.raise ⟨code⟩
  hostTrap := wrapError
  lookupTrap := i.lookupTrap
  badSignature := i.badSignature
  try_mut caller s := (match caller with | some c => .ok c | none => .error 0, s)
  add_fuel_to_vm c _ := transfer i .replenish c

theorem charge (phase : Metered.Phase) (s : W H S) :
    Metered.step (access (convert i)) phase s =
      ((meter i phase s).1.mapError wrapError, (meter i phase s).2) := by
  simp only [meter, Metered.step, access, convert]
  split <;> rfl

theorem trace (req : Request D) (s : W H S) :
    Traced.step (site (helper i.hooks)) req s =
      if test s then ((notify i req s).1.mapError wrapError, (notify i req s).2)
      else (.ok (), s) := by
  rw [run]
  simp only [test, decide_eq_true_eq]
  rfl

theorem roundtrip (r : Except (Err D) Bits) :
    (r.map Value.fromU32).map Value.major = r := by
  cases r <;> simp [Except.map, Value.fromU32]

end SorobanUniversal.Sequence.Dataflow
#assert_module_standard_axioms
#emit_soroban_theorem_type SorobanUniversal.Sequence.Dataflow.charge
#emit_soroban_theorem_type SorobanUniversal.Sequence.Dataflow.trace
#emit_soroban_theorem_type SorobanUniversal.Sequence.Dataflow.roundtrip
