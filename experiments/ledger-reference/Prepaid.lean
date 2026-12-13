import FuelCounter
import Settlement

namespace LedgerIntegration
open Aeneas Aeneas.Std srbl_host30.soroban_env_host.ledger_info
open SorobanLean.Host ChargeTrace LedgerRates FuelCounter

/-- Single-block Wasmi cost fragment. The terminal end emits a return.
Only the immediate encodings appearing in the pinned guest are accepted. -/
def bodyCost : List Nat → Option Nat
  | [11] => some 1
  | 16 :: i :: 128 :: 128 :: 128 :: 0 :: xs =>
    if i == 128 || i == 129 then (bodyCost xs).map (67 + ·) else none
  | op :: i :: xs =>
    if (op == 32 || op == 33 || op == 34 || op == 65 || op == 66) && i < 64 then
      (bodyCost xs).map (1 + ·)
    else if [136,167,107,75,27,173,134,132].contains op then
      (bodyCost (i :: xs)).map (1 + ·)
    else none
  | _ => none

/-- One entry debit, three locals and one kept value round down at eight per unit. -/
def blockCost : Option Nat :=
  (bodyCost ((Remaining.guest.drop Remaining.header.length).take 45)).map
    (fun n => 1 + 3 / 8 + n + 1 / 8)

set_option maxRecDepth 8192 in
theorem prepaid : blockCost = some 157 := by rfl

def metered (info : LedgerInfo) (p : Pair) : Result (Answer × Pair) := do
  let supply ← refill p
  match supply, blockCost with
  | some fuel, some n =>
    let step := FuelCounter.run ⟨fuel, fuel⟩ [UInt64.ofNat n]
    match step.1 with
    | .done => settled info (consumed step.2) 0 0 p
    | .outOfFuel =>
      let charge ← series p [encode {cost := .WasmInsnExec, count := consumed step.2}]
      Result.ok (finish (.error (.hostError 7 5)) charge.1, charge.2)
  | _, _ => Result.ok (.ok none, p)

def modeled (ctx : LedgerContext.Info) (schedule : Meter.Schedule) (s : Budget.State) :
    Answer × Budget.State :=
  if 157 ≤ (s.fuelRemaining (schedule .WasmInsnExec).1.constant).toNat then
    specification ctx schedule 157 0 0 s
  else
    let response := Budget.run s [Meter.request schedule .WasmInsnExec none 0]
    (finish (.error (.hostError 7 5)) response.1, response.2)

theorem metered_agrees (info : LedgerInfo) (ctx : LedgerContext.Info)
    (seq : ctx.sequence = info.sequence_number.bv)
    (ttl : ctx.maxEntryTtl = info.max_entry_ttl.bv) (p : Pair) :
    ∃ answer r, metered info p = .ok (answer, r) ∧
      modeled ctx (rates p) (view p) = (answer, view r) ∧
      answer ≠ .ok none ∧ rates r = rates p := by
  let price := ((rates p) .WasmInsnExec).1.constant
  let start := fresh (view p) price
  unfold metered modeled
  rw [refill_agrees, bind_ok, prepaid]
  simp only [show UInt64.ofNat 157 = 157 by rfl]
  by_cases h : 157 ≤ ((view p).fuelRemaining price).toNat
  · have done := fresh_success (view p) price [157] h
    rw [ite_eq_left h]
    simp only [fresh, price] at done
    simp only [done.1, done.2]
    exact settled_agrees info ctx seq ttl 157 0 0 p
  · have low : start.remaining < 157 := UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_not_ge h)
    have stop := consume_failed start 157 [] low
    rw [ite_eq_right h]
    obtain ⟨status, r, paid, final⟩ := many p [encode {cost := .WasmInsnExec, count := 0}]
    have stable' := stable p r _ _ paid
    simp only [List.map_cons, List.map_nil, LedgerRates.price, priced] at final
    simp only [start, fresh, price] at stop
    simp only [stop, consumed, UInt64.sub_self, paid, bind_ok, final]
    refine ⟨finish (.error (.hostError 7 5)) status, r, rfl, rfl, ?_, stable'⟩
    cases status <;> simp [finish]

end LedgerIntegration
#assert_module_standard_axioms
#emit_soroban_theorem_type LedgerIntegration.prepaid
#emit_soroban_theorem_type LedgerIntegration.metered_agrees
