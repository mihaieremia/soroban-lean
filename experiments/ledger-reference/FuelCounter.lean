import SorobanLean.Host.Meter

/-!
Ordinary metering enabled, with successful store access. The counter follows
soroban-wasmi 29.0.0 src/store.rs Fuel (SHA256
b9016f901590b02d276b99e6c8de3f49ccc5c35b8b151e8c761bac3d673a8051)
and soroban-env-host 30.0.1 src/vm/fuel_refillable.rs.
Each list element is one attempted debit, which may represent an entire
instruction block. Translation of a module to debits is a separate obligation.
-/
namespace FuelCounter
open SorobanLean.Host

structure Counter where
  remaining : UInt64
  total : UInt64
  deriving DecidableEq, Repr

def valid (f : Counter) : Prop := f.remaining ≤ f.total

def reset (_ : Counter) : Counter := ⟨0, 0⟩

def consumed (f : Counter) : UInt64 := f.total - f.remaining

def clean (f : Counter) : Prop := consumed f = 0 ∧ f.total = 0

/-- None denotes the panic in Fuel::add_fuel on total overflow. -/
def add (f : Counter) (d : UInt64) : Option Counter :=
  if f.total.toNat + d.toNat < UInt64.size then
    some ⟨f.remaining + d, f.total + d⟩
  else none

theorem add_spec (f g : Counter) (d : UInt64) (v : valid f) (h : add f d = some g) :
    valid g ∧ consumed g = consumed f ∧
    g.remaining.toNat = f.remaining.toNat + d.toNat ∧ g.total.toNat = f.total.toNat + d.toNat := by
  unfold add at h
  split at h
  · cases h
    simp only [valid, UInt64.le_iff_toNat_le] at v
    have left : f.remaining.toNat + d.toNat < UInt64.size := by omega
    simp only [valid, UInt64.le_iff_toNat_le, UInt64.toNat_add, Nat.mod_eq_of_lt left,
      Nat.mod_eq_of_lt (by assumption : f.total.toNat + d.toNat < UInt64.size), consumed]
    refine ⟨by omega, ?_, trivial, trivial⟩
    rw [← UInt64.toNat_inj, UInt64.toNat_sub_of_le, UInt64.toNat_sub_of_le]
    all_goals
      simp only [UInt64.le_iff_toNat_le, UInt64.toNat_add, Nat.mod_eq_of_lt left,
        Nat.mod_eq_of_lt (by assumption : f.total.toNat + d.toNat < UInt64.size)]
      omega
  · contradiction

def fresh (b : Budget.State) (price : UInt64) : Counter :=
  ⟨b.fuelRemaining price, b.fuelRemaining price⟩

def supply (f : Counter) (b : Budget.State) (price : UInt64) : Option Counter :=
  if consumed f = 0 ∧ f.total = 0 then add f (b.fuelRemaining price) else none

theorem supply_reset (f : Counter) (b : Budget.State) (price : UInt64) :
    clean (reset f) ∧ supply (reset f) b price = some (fresh b price) := by
  have bound : (b.fuelRemaining price).toNat < UInt64.size := UInt64.toNat_lt _
  simp [supply, clean, reset, consumed, add, bound, fresh]

inductive Status where
  | done | outOfFuel
  deriving DecidableEq, Repr

def consume (f : Counter) (d : UInt64) : Status × Counter :=
  if d ≤ f.remaining then (.done, {f with remaining := f.remaining - d})
  else (.outOfFuel, f)

def run (f : Counter) : List UInt64 → Status × Counter
  | [] => (.done, f)
  | d :: ds =>
    match consume f d with
    | (.done, q) => run q ds
    | (.outOfFuel, q) => (.outOfFuel, q)

def cost (ds : List UInt64) : Nat := (ds.map UInt64.toNat).sum

theorem consume_failed (f : Counter) (d : UInt64) (ds : List UInt64)
    (over : f.remaining < d) : run f (d :: ds) = (.outOfFuel, f) := by
  simp [run, consume, UInt64.not_le.mpr over]

/-- Every run stops at its first unaffordable debit or finishes all debits.
The residual counter need not be zero when out of fuel. -/
theorem prefix_spec (f : Counter) (ds : List UInt64) :
    ∃ paid rest, ds = paid ++ rest ∧ cost paid ≤ f.remaining.toNat ∧
      (run f ds).2.total = f.total ∧
      (run f ds).2.remaining.toNat + cost paid = f.remaining.toNat ∧
      match rest with
      | [] => (run f ds).1 = .done
      | d :: _ => (run f ds).1 = .outOfFuel ∧ (run f ds).2.remaining < d := by
  induction ds generalizing f with
  | nil => exact ⟨[], [], rfl, Nat.zero_le _, rfl, rfl, rfl⟩
  | cons d ds ih =>
    by_cases h : d ≤ f.remaining
    · let q : Counter := {f with remaining := f.remaining - d}
      obtain ⟨paid, rest, parts, enough, same, amount, stop⟩ := ih q
      have sub : q.remaining.toNat = f.remaining.toNat - d.toNat :=
        UInt64.toNat_sub_of_le _ _ h
      rw [UInt64.le_iff_toNat_le] at h
      have step : run f (d :: ds) = run q ds := by
        simp [run, consume, q, UInt64.le_iff_toNat_le.mpr h]
      rw [step]
      have more : cost (d :: paid) = d.toNat + cost paid := rfl
      exact ⟨d :: paid, rest, congrArg (d :: ·) parts, by omega, same, by omega, stop⟩
    · have over := UInt64.not_le.mp h
      rw [consume_failed f d ds over]
      exact ⟨[], d :: ds, rfl, Nat.zero_le _, rfl, rfl, rfl, over⟩

theorem run_spec (f : Counter) (ds : List UInt64) (v : valid f) :
    valid (run f ds).2 ∧ consumed (run f ds).2 ≤ f.total ∧
    ((run f ds).1 = .done ↔ cost ds ≤ f.remaining.toNat) ∧
    ((run f ds).1 = .done →
      (consumed (run f ds).2).toNat = (consumed f).toNat + cost ds) := by
  obtain ⟨paid, rest, parts, enough, same, amount, stop⟩ := prefix_spec f ds
  have final : valid (run f ds).2 := by
    simp only [valid, UInt64.le_iff_toNat_le] at v ⊢
    rw [same]
    omega
  have charged : (consumed (run f ds).2).toNat = (consumed f).toNat + cost paid := by
    rw [consumed, consumed, UInt64.toNat_sub_of_le _ _ final, UInt64.toNat_sub_of_le _ _ v, same]
    rw [valid, UInt64.le_iff_toNat_le] at v
    omega
  refine ⟨final, ?_, ?_⟩
  · rw [UInt64.le_iff_toNat_le, consumed, UInt64.toNat_sub_of_le _ _ final, same]
    exact Nat.sub_le _ _
  · cases rest with
    | nil =>
      rw [List.append_nil] at parts
      exact ⟨⟨fun _ => parts.symm ▸ enough, fun _ => stop⟩, fun _ => parts.symm ▸ charged⟩
    | cons d more =>
      obtain ⟨failed, short⟩ := stop
      have total : cost ds = cost paid + (d.toNat + cost more) := by
        rw [parts]
        simp [cost]
      rw [UInt64.lt_iff_toNat_lt] at short
      have fail : ¬ cost ds ≤ f.remaining.toNat := by omega
      simp [failed, fail]

theorem fresh_success (b : Budget.State) (price : UInt64) (ds : List UInt64)
    (enough : cost ds ≤ (b.fuelRemaining price).toNat) :
    (run (fresh b price) ds).1 = .done ∧
    consumed (run (fresh b price) ds).2 = UInt64.ofNat (cost ds) := by
  obtain ⟨_, _, iff, eq⟩ := run_spec (fresh b price) ds (UInt64.le_refl _)
  have ok := iff.mpr enough
  refine ⟨ok, ?_⟩
  have val := eq ok
  simp [consumed, fresh] at val
  rw [← UInt64.toNat_inj]
  exact val.trans (UInt64.toNat_ofNat_of_lt
    (Nat.lt_of_le_of_lt enough (UInt64.toNat_lt _))).symm

theorem fresh_failure (b : Budget.State) (price : UInt64) (ds : List UInt64)
    (over : (b.fuelRemaining price).toNat < cost ds) :
    (run (fresh b price) ds).1 = .outOfFuel ∧
    ∃ paid d rest, ds = paid ++ (d :: rest) ∧
      (consumed (run (fresh b price) ds).2).toNat = cost paid ∧
      cost paid ≤ (b.fuelRemaining price).toNat ∧
      (b.fuelRemaining price).toNat < cost paid + d.toNat := by
  obtain ⟨paid, rest, parts, enough, same, amount, stop⟩ := prefix_spec (fresh b price) ds
  cases rest with
  | nil =>
    rw [List.append_nil] at parts
    exact False.elim ((Nat.not_le.mpr over) (parts.symm ▸ enough))
  | cons d more =>
    obtain ⟨failed, short⟩ := stop
    have v := (run_spec (fresh b price) ds (UInt64.le_refl _)).1
    rw [UInt64.lt_iff_toNat_lt] at short
    change _ + cost paid = (b.fuelRemaining price).toNat at amount
    refine ⟨failed, paid, d, more, parts, ?_, enough, by omega⟩
    rw [consumed, UInt64.toNat_sub_of_le _ _ v, same]
    change (b.fuelRemaining price).toNat - _ = _
    omega

/-- Consumed fuel converts to a charge within the original CPU balance even
if the VM ran out of fuel midway through the supplied list. -/
theorem cpu_bound (b : Budget.State) (price : UInt64) (ds : List UInt64) :
    price.toNat * (consumed (run (fresh b price) ds).2).toNat ≤
      b.cpu.limit.toNat - b.cpu.net.toNat := by
  have fits := (run_spec (fresh b price) ds (UInt64.le_refl _)).2.1
  change _ ≤ b.fuelRemaining price at fits
  have bound : b.cpu.limit.toNat - b.cpu.net.toNat < UInt64.size :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (UInt64.toNat_lt _)
  have rem : b.cpu.remaining.toNat = b.cpu.limit.toNat - b.cpu.net.toNat :=
    UInt64.toNat_ofNat_of_lt bound
  rw [UInt64.le_iff_toNat_le, Budget.State.fuelRemaining, UInt64.toNat_div, rem] at fits
  have p : price.toNat ≤ (max price 1).toNat := by
    simp only [UInt64.max_def, UInt64.le_iff_toNat_le, UInt64.toNat_one]
    have one := UInt64.toNat_one
    split <;> omega
  have positive : 0 < (max price 1).toNat := by
    simp only [UInt64.max_def, UInt64.le_iff_toNat_le, UInt64.toNat_one]
    have one := UInt64.toNat_one
    split <;> omega
  rw [Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left _ p) ((Nat.le_div_iff_mul_le positive).mp fits)

/-- The host first charges the consumed amount, and only resets on success.
A failed memory charge leaves the VM counter intact. -/
def settle (b : Budget.State) (rates : Meter.Schedule) (f : Counter) : Budget.Outcome × Counter :=
  let out := Budget.charge b (Meter.request rates .WasmInsnExec none (consumed f))
  (out, match out.1 with | .ok _ => reset f | .error _ => f)

/-- A zero-memory tariff with both initial balances in bounds settles
the exact CPU amount with no saturation, then permits the next refill. -/
theorem settle_exact (b : Budget.State) (rates : Meter.Schedule) (ds : List UInt64)
    (cpu : b.cpu.net ≤ b.cpu.limit) (mem : b.memory.net ≤ b.memory.limit)
    (free : (rates .WasmInsnExec).2.constant = 0) :
    let price := (rates .WasmInsnExec).1.constant
    let f := (run (fresh b price) ds).2
    let out := settle b rates f
    out.1.1 = .ok () ∧
    out.1.2.cpu.net.toNat = b.cpu.net.toNat + price.toNat * (consumed f).toNat ∧
    out.1.2.memory.net = b.memory.net ∧
    supply out.2 out.1.2 price = some (fresh out.1.2 price) := by
  intro price f out
  let r := Meter.request rates .WasmInsnExec none (consumed f)
  have bound : price.toNat * (consumed f).toNat ≤ b.cpu.limit.toNat - b.cpu.net.toNat :=
    cpu_bound b price ds
  have c := b.cpu.limit.toNat_lt
  have m := b.memory.net.toNat_lt
  have computed : (r.cpuAfter b).net.toNat =
      b.cpu.net.toNat + price.toNat * (consumed f).toNat := by
    change (b.cpu.add ((rates .WasmInsnExec).1.evaluate (consumed f) none)).net.toNat = _
    simp only [Budget.Dimension.add, Budget.saturate_spec, Budget.evaluate_none, Budget.ceiling]
    unfold price at *
    rw [UInt64.le_iff_toNat_le] at cpu
    omega
  have memory : (r.memoryAfter b).net = b.memory.net := by
    change (b.memory.add ((rates .WasmInsnExec).2.evaluate (consumed f) none)).net = _
    rw [← UInt64.toNat_inj]
    simp only [Budget.Dimension.add, Budget.saturate_spec, Budget.evaluate_none, Budget.ceiling, free,
      UInt64.toNat_zero, Nat.zero_mul]
    omega
  have charged := (Budget.success_iff b r).mpr ⟨rfl, by
    rw [UInt64.le_iff_toNat_le, computed]
    rw [UInt64.le_iff_toNat_le] at cpu
    omega, by rw [memory]; exact mem⟩
  unfold out settle
  rw [show Meter.request rates .WasmInsnExec none (consumed f) = r from rfl, charged]
  exact ⟨rfl, computed, memory, (supply_reset f _ _).2⟩

-- Nonzero residual fuel survives a failed larger debit.
#guard run ⟨7, 7⟩ [3, 5, 1] = (.outOfFuel, ⟨4, 7⟩)
#guard run ⟨7, 7⟩ [3, 4, 0] = (.done, ⟨0, 7⟩)
#guard add ⟨0, 18446744073709551615⟩ 1 = none
#guard supply ⟨0, 7⟩ Meter.initial 1 = none
#guard (settle ⟨⟨10, 0, 0⟩, ⟨0, 0, 0⟩⟩ (fun _ => (⟨1, 0⟩, ⟨1, 0⟩)) ⟨4, 7⟩).2 = ⟨4, 7⟩

end FuelCounter
#assert_module_standard_axioms
#emit_soroban_theorem_type FuelCounter.fresh_success
#emit_soroban_theorem_type FuelCounter.fresh_failure
#emit_soroban_theorem_type FuelCounter.cpu_bound
#emit_soroban_theorem_type FuelCounter.settle_exact
