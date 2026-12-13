import SorobanLean.Host.MeterRefinement

namespace MeterRefinementTests
open SorobanLean.Host SorobanLean.Host.Meter SorobanLean.Host.Budget

def calls : List (Batch.Item Nat) :=
  [(stringLen "ok".toUTF8, 1), (stringLen "abc".toUTF8, 2)]

def budget (cpu memory : UInt64) : State := ⟨{limit := cpu}, {limit := memory}⟩

-- Two dispatches, four visits, and three units of VM fuel.
theorem exact_budget : (Batch.invoke defaults (budget 842 0) calls).1 = .ok [2, 3] := rfl
theorem one_short : (Batch.invoke defaults (budget 841 0) calls).1 = .error (.hostError 7 5) := rfl
theorem failed_usage : (Batch.invoke defaults (budget 841 0) calls).2.cpu.net = 842 := rfl

-- Memory exhaustion halts before the second call. The failed allocation
-- still contributes 80 bytes to both net usage and peak usage.
def allocs : List (Batch.Item ByteArray) := [(bytesNew, 0), (bytesNew, 5)]
theorem allocation_failure : (Batch.invoke defaults (budget 10000 79) allocs).1 = .error (.hostError 7 5) := rfl
theorem allocation_usage : (Batch.invoke defaults (budget 10000 79) allocs).2.memory.net = 80 := rfl
theorem allocation_peak : (Batch.invoke defaults (budget 10000 79) allocs).2.memory.peak = 80 := rfl
theorem no_later_fuel : (Batch.invoke defaults (budget 10000 79) allocs).2.cpu.net = 737 := rfl

-- Empty batches do not introduce a budget check.
theorem empty_batch : (Batch.invoke defaults ⟨{net := 1, limit := 0}, {limit := 0}⟩
    ([] : List (Batch.Item Nat))).1 = .ok [] := rfl

theorem sufficient (rates : Schedule) (s : State) (xs : List (Batch.Item Nat))
    (ok : Fits s (Batch.trace rates xs)) :
    (Batch.invoke rates s xs).1 = .ok (Batch.values xs) :=
  (Batch.success_iff _ _ _ _).mpr ⟨.inr ok, rfl⟩

end MeterRefinementTests
#assert_module_standard_axioms
