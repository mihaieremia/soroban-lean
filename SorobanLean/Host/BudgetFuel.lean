import SorobanLean.Host.BudgetDispatch

namespace SorobanLean.Host.Budget

/-- Projection of wasmi's fuel counters with fuel metering enabled. -/
structure VmFuel where
  consumed : UInt64 := 0
  total : UInt64 := 0
  deriving Repr, DecidableEq

/-- A Wasmi block must have enough remaining fuel for the whole charge.
A rejected charge preserves both counters. -/
def consumeWasmiFuel (fuel : VmFuel) (delta : UInt64) : Except Unit Unit × VmFuel :=
  if delta ≤ fuel.total - fuel.consumed then
    (.ok (), { fuel with consumed := fuel.consumed + delta })
  else
    (.error (), fuel)

def availableWasmiFuel (schedule : Schedule) (state : Meter) : UInt64 :=
  UInt64.ofNat (state.normal.cpu.limit.toNat - state.normal.cpu.consumed.toNat) /
    max (schedule.cpu CostType.wasmInsnExec).constant 1

/-- The caller may refill only a clean store. Refill itself does not charge the host. -/
def refillWasmiFuel (schedule : Schedule) (state : Meter) (fuel : VmFuel) :
    Except Unit VmFuel :=
  if fuel.consumed = 0 ∧ fuel.total = 0 then .ok { total := availableWasmiFuel schedule state }
  else .error ()

/-- Settlement charges consumed fuel as `WasmInsnExec` and resets wasmi only after success. -/
def settleWasmiFuel (schedule : Schedule) (state : Meter) (fuel : VmFuel) :
    Except MeterError Unit × Meter × VmFuel :=
  let (result, next) := bulkCharge schedule state CostType.wasmInsnExec fuel.consumed none
  match result with
  | .error error => (.error error, next, fuel)
  | .ok () => (.ok (), next, {})

theorem settleWasmiFuel_failure (schedule : Schedule) (state : Meter) (fuel : VmFuel)
    (error : MeterError) (next : Meter)
    (charged : bulkCharge schedule state CostType.wasmInsnExec fuel.consumed none =
      (.error error, next)) :
    settleWasmiFuel schedule state fuel = (.error error, next, fuel) := by
  simp [settleWasmiFuel, charged]

theorem settleWasmiFuel_success (schedule : Schedule) (state : Meter) (fuel : VmFuel)
    (next : Meter)
    (charged : bulkCharge schedule state CostType.wasmInsnExec fuel.consumed none =
      (.ok (), next)) :
    settleWasmiFuel schedule state fuel = (.ok (), next, {}) := by
  simp [settleWasmiFuel, charged]

theorem availableWasmiFuel_spec (schedule : Schedule) (state : Meter) :
    (availableWasmiFuel schedule state).toNat =
      (state.normal.cpu.limit.toNat - state.normal.cpu.consumed.toNat) /
        (max (schedule.cpu CostType.wasmInsnExec).constant 1).toNat := by
  simp only [availableWasmiFuel, UInt64.toNat_div, UInt64.toNat_ofNat']
  rw [Nat.mod_eq_of_lt]
  exact Nat.lt_of_le_of_lt (Nat.sub_le ..) state.normal.cpu.limit.toNat_lt

theorem availableWasmiFuel_rounding (schedule : Schedule) (state : Meter) :
    let remaining := state.normal.cpu.limit.toNat - state.normal.cpu.consumed.toNat
    let unitCost := (max (schedule.cpu CostType.wasmInsnExec).constant 1).toNat
    let supplied := (availableWasmiFuel schedule state).toNat
    unitCost * supplied ≤ remaining ∧ remaining - unitCost * supplied < unitCost := by
  rw [availableWasmiFuel_spec]
  dsimp
  have nonzero : 0 < (max (schedule.cpu CostType.wasmInsnExec).constant 1).toNat := by
    have unitBound : (1 : UInt64) ≤ max (schedule.cpu CostType.wasmInsnExec).constant 1 :=
      by
        rw [UInt64.max_def]
        split
        · exact UInt64.le_refl _
        · rename_i h
          rw [UInt64.le_iff_toNat_le] at h ⊢
          omega
    have natBound := UInt64.le_iff_toNat_le.mp unitBound
    change 1 ≤ _ at natBound
    omega
  constructor
  · exact Nat.mul_div_le ..
  · rw [← Nat.mod_eq_sub_mul_div]
    exact Nat.mod_lt _ nonzero

end SorobanLean.Host.Budget
