import Tracker
namespace LedgerRates
open Aeneas Aeneas.Std srbl_host30 SorobanLean.Host HostCostProof ChargeTrace
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem aligned (c : Meter.Cost) :
    (read_discriminant (entry c).1 : Std.I32).val = (c.row.index.val : Int) ∧
    (entry c).2 = c.row.expectsInput := by
  cases c <;> decide

structure Event where
  cost : Meter.Cost
  input : Option UInt64 := none
  count : UInt64 := 1

def encode (e : Event) : Instruction :=
  ⟨(entry e.cost).1, scalar e.count, e.input.map scalar, (entry e.cost).2⟩

def rates (p : Pair) : Meter.Schedule := fun c =>
  let r := request p (encode {cost := c})
  (r.cpu, r.memory)

def priced (p : Pair) (e : Event) := Meter.request (rates p) e.cost e.input e.count

theorem price (p : Pair) (e : Event) :
    request p (encode e) = priced p e := by
  cases e with
  | mk c input count =>
    cases input <;> simp only [priced, Meter.request, rates, request, encode, (aligned c).2] <;> rfl

theorem sequence (p : Pair) (es : List Event) :
    ∃ status next, series p (es.map encode) = .ok (status, next) ∧
      Budget.run (view p) (es.map (priced p)) = (status, view next) := by
  obtain ⟨s, q, run, eq⟩ := many p (es.map encode)
  rw [List.map_map, show request p ∘ encode = priced p from funext (price p)] at eq
  exact ⟨s, q, run, eq⟩

theorem stable (p q : Pair) (xs : List Instruction) (s : Status)
    (h : series p xs = .ok (s, q)) : rates q = rates p := by
  induction xs generalizing p with
  | nil =>
    simp [series] at h
    rw [h.2]
  | cons x xs ih =>
    obtain ⟨status, mid, step_ok, _, same⟩ := one p x
    have hm : rates mid = rates p := by unfold rates; rw [funext same]
    rw [series, step_ok, bind_ok] at h
    cases status with
    | error err =>
      simp at h
      rw [← h.2]
      exact hm
    | ok u => exact (ih mid h).trans hm

def boundary (fuel : UInt64) : List Instruction :=
  [encode {cost := .WasmInsnExec, count := fuel}, encode {cost := .DispatchHostFunction}]

theorem boundary_price (p : Pair) (fuel : UInt64) :
    (boundary fuel).map (request p) =
      [Meter.request (rates p) .WasmInsnExec none fuel, Meter.request (rates p) .DispatchHostFunction] := by
  simp only [boundary, List.map_cons, List.map_nil, price, priced]

end LedgerRates
#assert_module_standard_axioms
#emit_soroban_theorem_type LedgerRates.aligned
#emit_soroban_theorem_type LedgerRates.sequence
#emit_soroban_theorem_type LedgerRates.stable
