import SorobanLean.Host.Error
import SorobanLean.ProofAudit

/-!
Protocol 30 metering, ordinary (non-shadow) mode. Reference is
soroban-env-host 30.0.0, src/budget/model.rs, dimension.rs and BudgetImpl::charge.
A request supplies the two components and expected input shape for one
already-resolved cost type. Reporting trackers, cost-table lookup, shadow
meters, VM dispatch and the completeness of a supplied charge trace are
outside this projection. No production resource bound follows from a
successful trace without a separate correspondence proof.
-/

namespace SorobanLean.Host.Budget

def ceiling : Nat := 2^64 - 1

/-- Truncate to the u64 range before converting, avoiding wraparound. -/
def saturate (n : Nat) : UInt64 := UInt64.ofNat (min n ceiling)

theorem saturate_spec (n : Nat) : (saturate n).toNat = min n ceiling := by
  apply UInt64.toNat_ofNat_of_lt
  exact Nat.lt_succ_of_le (Nat.min_le_right n ceiling)

structure Component where
  constant : UInt64
  scaledLinear : UInt64

/-- The nonnegative on-chain linear coefficient already has seven fractional bits. -/
def Component.fromConfig (constant linear : Int64) : Except HostError Component :=
  if constant < 0 ∨ linear < 0 then .error (.hostError 2 2)
  else .ok ⟨constant.toUInt64, linear.toUInt64⟩

def Component.evaluate (c : Component) (iterations : UInt64) (input : Option UInt64) : UInt64 :=
  let fixed := saturate (c.constant.toNat * iterations.toNat)
  match input with
  | none => fixed
  | some x =>
    let product := saturate (c.scaledLinear.toNat * x.toNat)
    let scaled := saturate (product.toNat * iterations.toNat)
    saturate (fixed.toNat + (scaled >>> 7).toNat)

/-- Rounding occurs once after the batched linear product, even at saturation. -/
theorem evaluate_some (c : Component) (n x : UInt64) :
    (c.evaluate n (some x)).toNat =
      min (min (c.constant.toNat * n.toNat) ceiling +
        min (min (c.scaledLinear.toNat * x.toNat) ceiling * n.toNat) ceiling / 128) ceiling := by
  simp only [Component.evaluate, saturate_spec, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  rfl

theorem evaluate_none (c : Component) (n : UInt64) :
    (c.evaluate n none).toNat = min (c.constant.toNat * n.toNat) ceiling :=
  saturate_spec _

structure Dimension where
  limit : UInt64
  net : UInt64 := 0
  peak : UInt64 := 0

def Dimension.add (d : Dimension) (amount : UInt64) : Dimension :=
  let net := saturate (d.net.toNat + amount.toNat)
  {d with net, peak := max d.peak net}

def Dimension.remaining (d : Dimension) : UInt64 :=
  UInt64.ofNat (d.limit.toNat - d.net.toNat)

theorem net_monotone (d : Dimension) (amount : UInt64) : d.net ≤ (d.add amount).net := by
  rw [UInt64.le_iff_toNat_le, Dimension.add]
  simp only [saturate_spec, ceiling]
  have := d.net.toNat_lt
  omega

theorem peak_bounds (d : Dimension) (amount : UInt64) :
    d.peak ≤ (d.add amount).peak ∧ (d.add amount).net ≤ (d.add amount).peak := by
  simp only [Dimension.add, UInt64.max_def, UInt64.le_iff_toNat_le]
  split <;> omega

structure State where
  cpu : Dimension
  memory : Dimension

/-- Memory is refunded on an explicit release. Provisioning observes the peak. -/
def State.refund (s : State) (amount : UInt64) : State :=
  {s with memory.net := UInt64.ofNat (s.memory.net.toNat - amount.toNat)}

theorem refund_spec (s : State) (amount : UInt64) :
    (s.refund amount).cpu = s.cpu ∧ (s.refund amount).memory.peak = s.memory.peak ∧
    (s.refund amount).memory.net.toNat = s.memory.net.toNat - amount.toNat := by
  refine ⟨rfl, rfl, ?_⟩
  apply UInt64.toNat_ofNat_of_lt
  exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) s.memory.net.toNat_lt

/-- The caller supplies the WasmInsnExec constant term from the schedule. -/
def State.fuelRemaining (s : State) (cpuPerFuel : UInt64) : UInt64 :=
  s.cpu.remaining / max cpuPerFuel 1

structure Request where
  cpu : Component
  memory : Component
  expectsInput : Bool
  iterations : UInt64
  input : Option UInt64

def Request.cpuAfter (r : Request) (s : State) : Dimension :=
  s.cpu.add (r.cpu.evaluate r.iterations r.input)

def Request.memoryAfter (r : Request) (s : State) : Dimension :=
  s.memory.add (r.memory.evaluate r.iterations r.input)

abbrev Outcome := Except HostError Unit × State

/-- Each dimension is debited before checking its limit. A CPU failure
    skips memory. Counts survive failures independently of ledger rollback. -/
def charge (s : State) (r : Request) : Outcome :=
  if r.input.isSome ≠ r.expectsInput then (.error (.hostError 7 7), s)
  else
    let cpu := r.cpuAfter s
    if cpu.net > s.cpu.limit then (.error (.hostError 7 5), {s with cpu})
    else
      let memory := r.memoryAfter s
      let next := {cpu, memory : State}
      if memory.net > s.memory.limit then (.error (.hostError 7 5), next)
      else (.ok (), next)

variable {s : State} {r : Request}

theorem shape_error (bad : r.input.isSome ≠ r.expectsInput) :
    charge s r = (.error (.hostError 7 7), s) := by simp [charge, bad]

theorem cpu_failure (shape : r.input.isSome = r.expectsInput)
    (over : (r.cpuAfter s).net > s.cpu.limit) :
    charge s r = (.error (.hostError 7 5), {s with cpu := r.cpuAfter s}) := by
  simp only [charge, shape, ne_eq, not_true_eq_false, ↓reduceIte]
  exact ite_eq_left over

theorem memory_failure (shape : r.input.isSome = r.expectsInput)
    (fits : (r.cpuAfter s).net ≤ s.cpu.limit) (over : (r.memoryAfter s).net > s.memory.limit) :
    charge s r = (.error (.hostError 7 5), ⟨r.cpuAfter s, r.memoryAfter s⟩) := by
  simp only [charge, shape, ne_eq, not_true_eq_false, ↓reduceIte]
  rw [ite_eq_right (UInt64.not_lt.mpr fits), ite_eq_left over]

theorem success_iff (s : State) (r : Request) :
    charge s r = (.ok (), ⟨r.cpuAfter s, r.memoryAfter s⟩) ↔
      r.input.isSome = r.expectsInput ∧ (r.cpuAfter s).net ≤ s.cpu.limit ∧
      (r.memoryAfter s).net ≤ s.memory.limit := by
  simp [charge]
  repeat' split
  all_goals simp_all [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] <;> omega

/-- Neither a tracker shape mismatch nor an exceeded limit becomes
    a recoverable contract result at the try-call boundary. -/
theorem failure_nonrecoverable (failed : charge s r = (.error err, next)) :
    HostError.recoveryCode err = none := by
  simp only [charge] at failed
  repeat' split at failed
  all_goals cases failed <;> rfl

/-- Stop at the first failure, retaining the offending debit. -/
def run (s : State) : List Request → Outcome
  | [] => (.ok (), s)
  | r :: rs =>
    match charge s r with
    | (.error err, next) => (.error err, next)
    | (.ok (), next) => run next rs

theorem stop_on_error (failed : charge s r = (.error err, next)) (rest : List Request) :
    run s (r :: rest) = (.error err, next) := by rw [run, failed]

end SorobanLean.Host.Budget
#assert_module_standard_axioms
