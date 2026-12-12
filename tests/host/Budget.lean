import SorobanLean.Host.Budget

namespace BudgetTests
open SorobanLean.Host.Budget

def full : UInt64 := 0xffffffffffffffff

theorem config :
    Component.fromConfig (-1) 3 = .error (.hostError 2 2) ∧
    Component.fromConfig 3 (-1) = .error (.hostError 2 2) ∧
    Component.fromConfig 3 5 = .ok ⟨3,5⟩ :=
  ⟨rfl, rfl, rfl⟩

/-- The three rounding vectors from soroban-env-host 30.0.0 model.rs. -/
theorem rounding :
    let model : Component := ⟨3,5⟩
    model.evaluate 1 (some 1) = 3 ∧ model.evaluate 1 (some 26) = 4 ∧
    model.evaluate 26 (some 1) = 79 :=
  ⟨rfl, rfl, rfl⟩

theorem linear_boundary :
    let model : Component := ⟨0,1⟩
    model.evaluate 1 (some 127) = 0 ∧ model.evaluate 1 (some 128) = 1 ∧
    model.evaluate 2 (some 64) = 1 ∧ model.evaluate 0 (some full) = 0 ∧
    model.evaluate full none = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem saturation :
    let linear : Component := ⟨0,2⟩
    linear.evaluate 1 (some full) = 144115188075855871 ∧
    linear.evaluate full (some 1) = 144115188075855871 ∧
    Component.evaluate ⟨full,0⟩ 2 none = full ∧
    Component.evaluate ⟨full,128⟩ 1 (some 1) = full :=
  ⟨rfl, rfl, rfl, rfl⟩

def initial : State := ⟨⟨10,4,4⟩, ⟨8,6,7⟩⟩
def fee (cpu memory : UInt64) : Request := ⟨⟨cpu,0⟩, ⟨memory,0⟩, false, 1, none⟩

theorem shape_first :
    charge initial {fee 100 100 with input := some 1} = (.error (.hostError 7 7), initial) ∧
    charge initial {fee 100 100 with expectsInput := true} = (.error (.hostError 7 7), initial) :=
  ⟨rfl, rfl⟩

theorem order :
    charge initial (fee 6 2) = (.ok (), ⟨⟨10,10,10⟩, ⟨8,8,8⟩⟩) ∧
    charge initial (fee 7 3) = (.error (.hostError 7 5), ⟨⟨10,11,11⟩, initial.memory⟩) ∧
    charge initial (fee 6 3) = (.error (.hostError 7 5), ⟨⟨10,10,10⟩, ⟨8,9,9⟩⟩) :=
  ⟨rfl, rfl, rfl⟩

theorem count_saturates :
    let d : Dimension := ⟨full,full,full⟩
    charge ⟨d,d⟩ (fee 1 1) = (.ok (), ⟨d,d⟩) := rfl

theorem stop_on_memory_failure :
    run initial [fee 2 1, fee 2 2, fee 99 99] =
      (.error (.hostError 7 5), ⟨⟨10,8,8⟩, ⟨8,9,9⟩⟩) := rfl

theorem refund_and_fuel :
    (initial.refund full).memory = ⟨8,0,7⟩ ∧
    charge (initial.refund 5) (fee 1 1) = (.ok (), ⟨⟨10,5,5⟩, ⟨8,2,7⟩⟩) ∧
    initial.fuelRemaining 0 = 6 ∧ initial.fuelRemaining 4 = 1 ∧
    (charge initial (fee 7 0)).2.cpu.remaining = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end BudgetTests
#assert_module_standard_axioms
