import NativeWasmiFuel.Code.Funs
import SorobanLean.Host.BudgetFuel

namespace NativeWasmiFuel.Bridge

open Aeneas.Std
open Code.store (Fuel)
open SorobanLean.Host.Budget

private def toWord (x : U64) : UInt64 := ⟨x.bv⟩

private def fromWord (x : UInt64) : U64 := ⟨x.toBitVec⟩

private theorem fromWord_toWord (x : U64) : fromWord (toWord x) = x := by
  cases x
  rfl

def budgetCounters (counter : Fuel) : VmFuel :=
  { consumed := toWord counter.total - toWord counter.remaining, total := toWord counter.total }

theorem fuel_consumed_matches (counter : Fuel) :
    Fuel.fuel_consumed counter = .ok (fromWord (budgetCounters counter).consumed) := by
  rfl

theorem reset_fuel_matches (counter : Fuel) :
    Fuel.reset_fuel counter = .ok { remaining := 0#u64, total := 0#u64 } := by
  rfl

theorem add_fuel_matches (counter : Fuel) (delta : U64) :
    Fuel.add_fuel counter delta =
      if counter.total.val + delta.val ≤ U64.max then
        .ok { remaining := fromWord (toWord counter.remaining + toWord delta),
              total := fromWord (toWord counter.total + toWord delta) }
      else .fail .panic := by
  have checked := U64.checked_add_bv_spec counter.total delta
  rw [Fuel.add_fuel]
  cases added : U64.checked_add counter.total delta with
  | none =>
    rw [added] at checked
    simp [lift, bind_ok, core.option.Option.unwrap_or_else,
      Code.store.Fuel.add_fuel.closure.Insts.CoreOpsFunctionFnOnceTupleU64.call_once,
      core.fmt.rt.Argument.new_display, core.fmt.Arguments.new, Nat.not_le.mpr checked]
    change Aeneas.Std.bind (.ok ()) (fun _ => Aeneas.Std.bind (.ok ())
      (fun _ => Aeneas.Std.bind (.ok ()) (fun _ => Result.fail .panic))) = _
    simp only [bind_ok]
  | some total =>
    rw [added] at checked
    obtain ⟨fits, _, bits⟩ := checked
    have total_matches : total = fromWord (toWord counter.total + toWord delta) :=
      U64.bv_eq_imp_eq _ _ bits
    simp [lift, bind_ok, core.option.Option.unwrap_or_else, fits, total_matches]
    rfl

theorem refill_clean_counter (counter : Fuel) (schedule : Schedule) (meter : Meter)
    (clean : budgetCounters counter = {}) :
    Fuel.add_fuel counter (fromWord (availableWasmiFuel schedule meter)) =
      .ok { remaining := fromWord (availableWasmiFuel schedule meter),
            total := fromWord (availableWasmiFuel schedule meter) } := by
  have totalWord : toWord counter.total = 0 := congrArg VmFuel.total clean
  have remainingWord : toWord counter.remaining = 0 := by
    have consumed := congrArg VmFuel.consumed clean
    change toWord counter.total - toWord counter.remaining = 0 at consumed
    rw [totalWord] at consumed
    have cancelled := congrArg (fun value => value + toWord counter.remaining) consumed
    simpa only [UInt64.sub_add_cancel, UInt64.zero_add] using cancelled.symm
  have totalZero : counter.total = 0#u64 := by
    rw [← fromWord_toWord counter.total, totalWord]
    rfl
  have fits : counter.total.val + (fromWord (availableWasmiFuel schedule meter)).val ≤ U64.max := by
    rw [totalZero, U64.max_eq]
    have bound := (fromWord (availableWasmiFuel schedule meter)).bv.isLt
    change (fromWord (availableWasmiFuel schedule meter)).val < 2^64 at bound
    change 0 + (fromWord (availableWasmiFuel schedule meter)).val ≤ _
    omega
  rw [add_fuel_matches, ite_eq_left fits, totalWord, remainingWord]
  simp [fromWord_toWord]

end NativeWasmiFuel.Bridge
