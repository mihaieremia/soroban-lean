import Std

namespace SorobanLean.Host.Budget

structure CostModel where
  constant : UInt64
  linearScaled : UInt64
  deriving Repr

def maxU64 : Nat := 2^64 - 1

def satAdd (x y : UInt64) : UInt64 :=
  UInt64.ofNat (min (x.toNat + y.toNat) maxU64)

def satMul (x y : UInt64) : UInt64 :=
  UInt64.ofNat (min (x.toNat * y.toNat) maxU64)

private theorem ofNat_min_toNat (x : Nat) :
    (UInt64.ofNat (min x maxU64)).toNat = min x maxU64 := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
  have h := Nat.min_le_right x maxU64
  change min x maxU64 < 2^64
  unfold maxU64 at *
  omega

theorem satAdd_spec (x y : UInt64) :
    (satAdd x y).toNat = min (x.toNat + y.toNat) maxU64 :=
  ofNat_min_toNat _

theorem satMul_spec (x y : UInt64) :
    (satMul x y).toNat = min (x.toNat * y.toNat) maxU64 :=
  ofNat_min_toNat _

/-- The validated Protocol 30 cost model saturates the linear product before dividing by 128. -/
def evaluate (cost : CostModel) (iterations : UInt64) (input : Option UInt64) : UInt64 :=
  let constant := satMul cost.constant iterations
  match input with
  | none => constant
  | some n =>
      let scaled := satMul (satMul cost.linearScaled n) iterations
      satAdd constant (scaled / 128)

theorem evaluate_constant (cost : CostModel) (iterations : UInt64) :
    (evaluate cost iterations none).toNat =
      min (cost.constant.toNat * iterations.toNat) maxU64 :=
  satMul_spec cost.constant iterations

theorem evaluate_linear (cost : CostModel) (iterations input : UInt64) :
    (evaluate cost iterations (some input)).toNat =
      min (min (cost.constant.toNat * iterations.toNat) maxU64 +
        min (min (cost.linearScaled.toNat * input.toNat) maxU64 * iterations.toNat) maxU64 / 128)
        maxU64 := by
  simp [evaluate, satAdd_spec, satMul_spec, UInt64.toNat_div]

structure Dimension where
  limit : UInt64
  consumed : UInt64
  peak : UInt64
  deriving Repr

structure State where
  cpu : Dimension
  memory : Dimension
  deriving Repr

inductive Error where
  | exceededLimit
  deriving DecidableEq, Repr

def Dimension.charge (dimension : Dimension) (amount : UInt64) : Dimension :=
  let consumed := satAdd dimension.consumed amount
  { dimension with consumed, peak := max dimension.peak consumed }

theorem dimension_charge_spec (dimension : Dimension) (amount : UInt64) :
    let out := dimension.charge amount
    out.limit = dimension.limit ∧
      out.consumed.toNat = min (dimension.consumed.toNat + amount.toNat) maxU64 ∧
      out.peak = max dimension.peak out.consumed := by
  simp [Dimension.charge, satAdd_spec]

/-- Normal-mode CPU and memory effects after valid metering parameters have been resolved. -/
def charge (state : State) (cpuCost memoryCost : UInt64) : Except Error Unit × State :=
  let cpu := state.cpu.charge cpuCost
  if cpu.limit < cpu.consumed then (.error .exceededLimit, { state with cpu })
  else
    let memory := state.memory.charge memoryCost
    let result := if memory.limit < memory.consumed then .error .exceededLimit else .ok ()
    (result, { cpu, memory })

theorem charge_cpu_exceeded (state : State) (cpuCost memoryCost : UInt64)
    (h : state.cpu.limit < (state.cpu.charge cpuCost).consumed) :
    charge state cpuCost memoryCost =
      (.error .exceededLimit, { state with cpu := state.cpu.charge cpuCost }) := by
  have exceeds : (state.cpu.charge cpuCost).limit < (state.cpu.charge cpuCost).consumed := h
  simp only [charge, ite_eq_left exceeds]

theorem charge_cpu_within_limit (state : State) (cpuCost memoryCost : UInt64)
    (h : ¬ state.cpu.limit < (state.cpu.charge cpuCost).consumed) :
    charge state cpuCost memoryCost =
      ((if state.memory.limit < (state.memory.charge memoryCost).consumed then
          .error .exceededLimit else .ok ()),
        { cpu := state.cpu.charge cpuCost, memory := state.memory.charge memoryCost }) := by
  have fits : ¬ (state.cpu.charge cpuCost).limit < (state.cpu.charge cpuCost).consumed := h
  simp only [charge, ite_eq_right fits]
  rfl

end SorobanLean.Host.Budget
