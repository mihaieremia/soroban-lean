import SorobanLean.Host.Budget

namespace SorobanLean.Host.Budget

/-- The XDR discriminants of Protocol 30 `ContractCostType` are contiguous from 0 to 94. -/
abbrev CostType := Fin 95

def CostType.wasmInsnExec : CostType := 0

def CostType.dispatchHostFunction : CostType := 4

/-- Input kinds follow the pinned host's `BudgetTracker::default`, keyed by XDR discriminant. -/
def CostType.takesInput (kind : CostType) : Bool :=
  match kind.val with
  | 1 => true -- MemAlloc
  | 2 => true -- MemCpy
  | 3 => true -- MemCmp
  | 6 => true -- ValSer
  | 7 => true -- ValDeser
  | 8 => true -- ComputeSha256Hash
  | 10 => true -- VerifyEd25519Sig
  | 11 => true -- VmInstantiation
  | 12 => true -- VmCachedInstantiation
  | 14 => true -- ComputeKeccak256Hash
  | 22 => true -- ChaCha20DrawBytes
  | 23 => true -- ParseWasmInstructions
  | 24 => true -- ParseWasmFunctions
  | 25 => true -- ParseWasmGlobals
  | 26 => true -- ParseWasmTableEntries
  | 27 => true -- ParseWasmTypes
  | 28 => true -- ParseWasmDataSegments
  | 29 => true -- ParseWasmElemSegments
  | 30 => true -- ParseWasmImports
  | 31 => true -- ParseWasmExports
  | 32 => true -- ParseWasmDataSegmentBytes
  | 34 => true -- InstantiateWasmFunctions
  | 35 => true -- InstantiateWasmGlobals
  | 36 => true -- InstantiateWasmTableEntries
  | 38 => true -- InstantiateWasmDataSegments
  | 39 => true -- InstantiateWasmElemSegments
  | 40 => true -- InstantiateWasmImports
  | 41 => true -- InstantiateWasmExports
  | 42 => true -- InstantiateWasmDataSegmentBytes
  | 55 => true -- Bls12381G1Msm
  | 57 => true -- Bls12381HashToG1
  | 60 => true -- Bls12381G2Msm
  | 62 => true -- Bls12381HashToG2
  | 63 => true -- Bls12381Pairing
  | 68 => true -- Bls12381FrPow
  | 78 => true -- Bn254Pairing
  | 83 => true -- Bn254FrPow
  | 85 => true -- Bn254G1Msm
  | 92 => true -- VerifyMlDsa44Sig
  | 93 => true -- VerifyMlDsa65Sig
  | 94 => true -- VerifyMlDsa87Sig
  | _ => false

structure CostTracker where
  iterations : UInt64 := 0
  inputs : Option UInt64 := none
  cpu : UInt64 := 0
  memory : UInt64 := 0
  deriving Repr, DecidableEq

structure Schedule where
  cpu : CostType → CostModel
  memory : CostType → CostModel

structure ShadowDimension where
  limit : UInt64
  consumed : UInt64 := 0
  deriving Repr, DecidableEq

structure Meter where
  normal : State
  shadowCpu : ShadowDimension
  shadowMemory : ShadowDimension
  inShadowMode : Bool := false
  meterCount : UInt32 := 0
  tracker : CostType → CostTracker := fun kind =>
    { inputs := if kind.takesInput then some 0 else none }

inductive MeterError where
  | internalError
  | exceededLimit
  deriving Repr, DecidableEq

private def finish (state : Meter) (limit consumed : UInt64) : Except MeterError Unit × Meter :=
  (if limit < consumed then .error .exceededLimit else .ok (), state)

private def record (state : Meter) (kind : CostType) (entry : CostTracker) : Meter :=
  { state with tracker := fun other => if other = kind then entry else state.tracker other }

private def nextMeterCount (count : UInt32) : UInt32 :=
  if count = 4294967295 then count else count + 1

private def chargeShadow (state : Meter) (cpuAmount memoryAmount : UInt64) :
    Except MeterError Unit × Meter :=
  let cpu := satAdd state.shadowCpu.consumed cpuAmount
  let next := { state with shadowCpu := { state.shadowCpu with consumed := cpu } }
  if state.shadowCpu.limit < cpu then (.error .exceededLimit, next)
  else
    let memory := satAdd state.shadowMemory.consumed memoryAmount
    finish { next with shadowMemory := { state.shadowMemory with consumed := memory } }
      state.shadowMemory.limit memory

private def chargeNormal (state : Meter) (kind : CostType) (iterations : UInt64)
    (input : Option UInt64) (cpuAmount memoryAmount : UInt64) : Except MeterError Unit × Meter :=
  let tracker := state.tracker kind
  let started := { tracker with iterations := satAdd tracker.iterations iterations }
  let state := record { state with meterCount := nextMeterCount state.meterCount } kind started
  let inputs : Except MeterError (Option UInt64) := match tracker.inputs, input with
    | none, none => .ok none
    | some total, some size => .ok (some (satAdd total (satMul size iterations)))
    | _, _ => .error MeterError.internalError
  match inputs with
  | .error error => (.error error, state)
  | .ok inputs =>
    let cpu := state.normal.cpu.charge cpuAmount
    let trackedCpu := { started with inputs, cpu := satAdd started.cpu cpuAmount }
    let next := record { state with normal := { state.normal with cpu } } kind trackedCpu
    if cpu.limit < cpu.consumed then (.error .exceededLimit, next)
    else
      let memory := state.normal.memory.charge memoryAmount
      let trackedMem := { trackedCpu with memory := satAdd trackedCpu.memory memoryAmount }
      finish (record { next with normal := { cpu, memory } } kind trackedMem)
        memory.limit memory.consumed

/-- Projection of `BudgetImpl::charge` after a successful budget borrow, for loaded cost models.
The host initializes a full model table even when the network configuration supplies fewer entries. -/
def bulkCharge (schedule : Schedule) (state : Meter) (kind : CostType) (iterations : UInt64)
    (input : Option UInt64) : Except MeterError Unit × Meter :=
  let cpuAmount := evaluate (schedule.cpu kind) iterations input
  let memoryAmount := evaluate (schedule.memory kind) iterations input
  if state.inShadowMode then chargeShadow state cpuAmount memoryAmount
  else chargeNormal state kind iterations input cpuAmount memoryAmount

theorem bulkCharge_shadow_projection (schedule : Schedule) (state : Meter) (kind : CostType)
    (iterations : UInt64) (input : Option UInt64) (shadow : state.inShadowMode = true) :
    let out := (bulkCharge schedule state kind iterations input).2
    out.normal = state.normal ∧ out.tracker = state.tracker ∧ out.meterCount = state.meterCount := by
  simp [bulkCharge, shadow, chargeShadow]
  split <;> simp [finish]

theorem bulkCharge_other_cost_type (schedule : Schedule) (state : Meter)
    (kind other : CostType) (iterations : UInt64) (input : Option UInt64)
    (distinct : other ≠ kind) :
    (bulkCharge schedule state kind iterations input).2.tracker other = state.tracker other := by
  unfold bulkCharge
  split
  · simp only [chargeShadow]
    split <;> simp [finish]
  · simp only [chargeNormal]
    split
    · simp [record, distinct]
    · split <;> simp [finish, record, distinct]

/-- Well-shaped normal charges agree with the two-dimensional budget transition. -/
theorem bulkCharge_normal_projection (schedule : Schedule) (state : Meter)
    (kind : CostType) (iterations : UInt64) (input : Option UInt64)
    (normal : state.inShadowMode = false)
    (shape : (state.tracker kind).inputs.isSome = input.isSome) :
    let amounts := charge state.normal (evaluate (schedule.cpu kind) iterations input)
      (evaluate (schedule.memory kind) iterations input)
    let out := bulkCharge schedule state kind iterations input
    out.1 = amounts.1.mapError (fun _ => .exceededLimit) ∧ out.2.normal = amounts.2 := by
  simp only [bulkCharge, normal, Bool.false_eq_true, ite_false, chargeNormal]
  cases tracked : (state.tracker kind).inputs <;> cases input <;> simp_all only [Option.isSome] <;> try contradiction
  all_goals
    simp only [record, charge]
    split
    · simp [Except.mapError]
    · simp only [finish, and_true]
      split <;> simp [Except.mapError]

/-- Input mismatch increments reporting counters before aborting without resource charges. -/
theorem bulkCharge_input_mismatch (schedule : Schedule) (state : Meter)
    (kind : CostType) (iterations : UInt64) (input : Option UInt64)
    (normal : state.inShadowMode = false)
    (shape : (state.tracker kind).inputs.isSome ≠ input.isSome) :
    let out := bulkCharge schedule state kind iterations input
    out.1 = .error .internalError ∧ out.2.normal = state.normal ∧
      out.2.tracker kind =
        { state.tracker kind with iterations := satAdd (state.tracker kind).iterations iterations } ∧
      out.2.meterCount = nextMeterCount state.meterCount := by
  simp only [bulkCharge, normal, Bool.false_eq_true, ite_false, chargeNormal]
  cases tracked : (state.tracker kind).inputs <;> cases input <;> simp_all [record]

/-- Every charge retains each tracker's input kind, including failed and shadow charges. -/
theorem bulkCharge_preserves_input_kind (schedule : Schedule) (state : Meter)
    (kind : CostType) (iterations : UInt64) (input : Option UInt64) (other : CostType) :
    ((bulkCharge schedule state kind iterations input).2.tracker other).inputs.isSome =
      (state.tracker other).inputs.isSome := by
  by_cases same : other = kind
  · subst other
    by_cases shadow : state.inShadowMode = true
    · rw [(bulkCharge_shadow_projection schedule state kind iterations input shadow).2.1]
    · simp only [bulkCharge, ite_eq_right shadow, chargeNormal]
      cases ht : (state.tracker kind).inputs <;> cases input <;>
        simp [record]
      all_goals split <;> simp [finish]
  · rw [bulkCharge_other_cost_type schedule state kind other iterations input same]

end SorobanLean.Host.Budget
