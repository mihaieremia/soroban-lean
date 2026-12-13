import Cells
import LifecycleProof

namespace SorobanUniversal.Sequence.TraceCells
open Joined Delivery

variable {S H D : Type}

abbrev Methods (H S D : Type) := Lifecycle.Hooks H Bits (Err D) (Host H S)
abbrev Request (D : Type) := Option (Except (Err D) Bits)

def eventOf : Request D → Lifecycle.Event Bits (Err D)
  | none => .envCall "get_ledger_sequence" []
  | some r => .envRet "get_ledger_sequence" r

def withFlag (s : Host H S) (f : BitVec 64) : Host H S :=
  put s {(fields s) with hookFlag := f}

/-- Present the actual borrowed count to callbacks that inspect their host. -/
def held (ops : Methods H S D) : Methods H S D :=
  {ops with invoke := fun h e f s => ops.invoke h e f (withFlag s f)}

def wrapError (e : Err D) : Trap D := .host ⟨(), e⟩

def complete (out : Lifecycle.Outcome (Err D) (Host H S)) : Except (Trap D) Unit × Host H S :=
  (out.1.mapError wrapError, withFlag out.2.2 out.2.1)

def helper (ops : Methods H S D) (request : Request D) : Step (Host H S) (Trap D) Unit := fun s =>
  let c := fields s
  complete (match request with
    | none => Lifecycle.traceCall (held ops) "get_ledger_sequence" [] c.hookFlag c.hook s
    | some r => Lifecycle.traceReturn (held ops) "get_ledger_sequence" r c.hookFlag c.hook s)

def hooks (ops : Methods H S D) : Hooks H S D :=
  ⟨fun _ => helper ops none, fun r => helper ops (some r)⟩

theorem present (c : Cells H) :
    second c = .yes ↔ LedgerBorrow.available c.hookFlag ∧ ∃ h, c.hook = some h := by
  unfold second observe
  simp only [LedgerBorrow.wrapping_test]
  cases c.hook <;> by_cases ok : LedgerBorrow.available c.hookFlag <;> simp [ok]

theorem selected (ops : Methods H S D) (request : Request D) (s : Host H S) :
    let c := fields s
    Traced.step (site (helper ops)) request s =
      if first c ≠ .yes ∧ LedgerBorrow.available c.hookFlag then
        match c.hook with
        | none => (.ok (), s)
        | some h =>
          let f := c.hookFlag + 1
          complete (Lifecycle.release (ops.invoke h (eventOf request) f (withFlag s f)))
      else (.ok (), s) := by
  rw [run]
  simp only [present]
  by_cases ok : LedgerBorrow.available (fields s).hookFlag
  · cases e : (fields s).hook <;> cases request <;>
      simp [present, helper, Lifecycle.call_exact, Lifecycle.return_exact, Lifecycle.run, ok, e, held, eventOf]
  · simp [present, ok]

/-- The gate and the helper see the same hook and counter. Thus the
    helper cannot take its busy diagnostic branch after this gate. -/
theorem report_independent (x y : Methods H S D) (same : x.invoke = y.invoke)
    (request : Request D) :
    Traced.step (site (helper x)) request = Traced.step (site (helper y)) request := by
  funext s
  rw [selected, selected, same]

theorem iff_called (c : Cells H) :
    first c ≠ .yes ∧ second c = .yes ↔
      (LedgerBorrow.available c.disableFlag → c.disabled = false) ∧
        LedgerBorrow.available c.hookFlag ∧ ∃ h, c.hook = some h := by
  rw [present]
  unfold first observe
  simp only [LedgerBorrow.wrapping_test]
  by_cases ok : LedgerBorrow.available c.disableFlag <;> cases b : c.disabled <;> simp [ok]

end SorobanUniversal.Sequence.TraceCells
#assert_module_standard_axioms
#emit_soroban_theorem_type SorobanUniversal.Sequence.TraceCells.present
#emit_soroban_theorem_type SorobanUniversal.Sequence.TraceCells.selected
#emit_soroban_theorem_type SorobanUniversal.Sequence.TraceCells.report_independent
#emit_soroban_theorem_type SorobanUniversal.Sequence.TraceCells.iff_called
