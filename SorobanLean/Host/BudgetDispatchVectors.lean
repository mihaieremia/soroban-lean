import SorobanLean.Host.BudgetDispatch

namespace SorobanLean.Host.Budget

private def nativeInputTypes : List Nat :=
  [1, 2, 3, 6, 7, 8, 10, 11, 12, 14, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36,
   38, 39, 40, 41, 42, 55, 57, 60, 62, 63, 68, 78, 83, 85, 92, 93, 94]

/-- Input kind for every XDR discriminant, observed with the pinned host's `get_tracker`. -/
theorem nativeInputTypes_match :
    ((List.finRange 95).filter CostType.takesInput).map Fin.val = nativeInputTypes := by
  decide

private def meterFixture (cpuLimit memoryLimit : UInt64) : Meter :=
  { normal := { cpu := ⟨cpuLimit, 0, 0⟩, memory := ⟨memoryLimit, 0, 0⟩ }
    shadowCpu := ⟨cpuLimit, 0⟩
    shadowMemory := ⟨memoryLimit, 0⟩ }

private def meteringFixture : Schedule :=
  { cpu := fun kind => if kind = 0 then ⟨5, 0⟩ else if kind = 1 then ⟨3, 3⟩ else ⟨0, 0⟩
    memory := fun kind => if kind = 0 then ⟨5, 0⟩ else if kind = 1 then ⟨2, 9⟩ else ⟨0, 0⟩ }

private def observe (cpuLimit memoryLimit : UInt64) (kind : CostType)
    (iterations : UInt64) (input : Option UInt64) :
    Option MeterError × UInt64 × UInt64 × CostTracker :=
  let (result, state) := bulkCharge meteringFixture (meterFixture cpuLimit memoryLimit)
    kind iterations input
  let error := match result with
    | .ok () => none
    | .error error => some error
  (error, state.normal.cpu.consumed, state.normal.memory.peak, state.tracker kind)

private def saturated : UInt64 := 18446744073709551615

/-- Result, CPU net, memory peak, and selected tracker from the pinned host budget.
Regenerate the observations with `cargo run --locked --manifest-path
tools/host-oracle/Cargo.toml --example budget_metering`. -/
theorem nativeBulkChargeCases_match :
    [ observe 100 100 1 3 (some 41)
    , observe 10 100 1 3 (some 41)
    , observe 100 13 1 3 (some 41)
    , observe 11 14 1 3 (some 41)
    , observe 100 100 1 3 none
    , observe 100 100 0 3 (some 41)
    , observe saturated saturated 1 saturated (some saturated)
    ] =
    [ (none, 11, 14, ⟨3, some 123, 11, 14⟩)
    , (some .exceededLimit, 11, 0, ⟨3, some 123, 11, 0⟩)
    , (some .exceededLimit, 11, 14, ⟨3, some 123, 11, 14⟩)
    , (none, 11, 14, ⟨3, some 123, 11, 14⟩)
    , (some .internalError, 0, 0, ⟨3, some 0, 0, 0⟩)
    , (some .internalError, 0, 0, ⟨3, none, 0, 0⟩)
    , (none, saturated, saturated, ⟨saturated, some saturated, saturated, saturated⟩)
    ] := by decide

end SorobanLean.Host.Budget
