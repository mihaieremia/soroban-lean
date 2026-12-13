import Actions
import SorobanLean.Host.MeterRefinement

namespace LedgerPhase
open SorobanLean.Host Budget LedgerRates LedgerActions

def requests (schedule : Meter.Schedule) (es : List Event) :=
  es.map fun e => Meter.request schedule e.cost e.input e.count

theorem charges (schedule : Meter.Schedule) (s : State) (es : List Event) :
    LedgerActions.run schedule s (es.map Action.charge) =
      Budget.run s (requests schedule es) := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    simp only [requests, List.map_cons, LedgerActions.run, advance, Budget.run]
    cases Budget.charge s (Meter.request schedule e.cost e.input e.count) with
    | mk a q => cases a with
      | error => rfl
      | ok => exact ih q

private theorem sameMax (a b c : UInt64) (h : b ≤ c) :
    max (max a b) c = max a c := by
  simp only [UInt64.max_def, UInt64.le_iff_toNat_le] at *
  split_ifs <;> first | rfl | omega

private theorem peakMax (a b : UInt64) (h : b ≤ a) : a = max a b := by
  simp only [UInt64.max_def, UInt64.le_iff_toNat_le] at *
  split <;> rw [← UInt64.toNat_inj]; omega

theorem metadata (s : State) (rs : List Request)
    (ok : (Budget.run s rs).1 = .ok ()) (cpu : s.cpu.net ≤ s.cpu.peak)
    (mem : s.memory.net ≤ s.memory.peak) :
    let t := (Budget.run s rs).2
    t.cpu.limit = s.cpu.limit ∧ t.memory.limit = s.memory.limit ∧
    t.cpu.peak = max s.cpu.peak t.cpu.net ∧ t.memory.peak = max s.memory.peak t.memory.net := by
  induction rs generalizing s with
  | nil => exact ⟨rfl, rfl, peakMax _ _ cpu, peakMax _ _ mem⟩
  | cons r rs ih =>
    obtain ⟨shape,c,m,_⟩ := (Meter.fits_cons s r rs).mp ((Meter.run_iff s _ (by simp)).mp ok)
    rw [Budget.run, (Budget.success_iff s r).mpr ⟨shape,c,m⟩] at ok ⊢
    let q := Meter.after s r
    have facts := ih q ok (peak_bounds _ _).2 (peak_bounds _ _).2
    have usage := Meter.Batch.final_usage (s := q) (rs := rs) ok
    have le (d : Dimension) (v : UInt64) (n : Nat)
        (eq : v.toNat = min (d.net.toNat + n) ceiling) : d.net ≤ v := by
      rw [UInt64.le_iff_toNat_le, eq]
      have := d.net.toNat_lt
      unfold ceiling
      omega
    refine ⟨facts.1, facts.2.1, ?_, ?_⟩
    · exact facts.2.2.1.trans (sameMax s.cpu.peak _ _ (le q.cpu _ _ usage.1))
    · exact facts.2.2.2.trans (sameMax s.memory.peak _ _ (le q.memory _ _ usage.2))

def state (n : UInt64) (m : Dimension) : State :=
  ⟨⟨100000000, n, n⟩, m⟩

def profile (es : List Event) : Bool × Nat × Nat :=
  let rs := requests Meter.defaults es
  (rs.all (fun r => r.input.isSome == r.expectsInput), Meter.cpuTotal rs, Meter.memoryTotal rs)

def updated (m : Dimension) (bytes : Nat) : Dimension :=
  let n := saturate (m.net.toNat + bytes)
  ⟨m.limit, n, max m.peak n⟩

theorem phase (es : List Event) (n : UInt64) (m : Dimension) (cpu bytes : Nat)
    (ne : es ≠ []) (costs : profile es = (true, cpu, bytes))
    (peak : m.net ≤ m.peak) (room : m.net.toNat + bytes ≤ m.limit.toNat) :
    if n.toNat + cpu ≤ 100000000 then
      LedgerActions.run Meter.defaults (state n m) (es.map Action.charge) = (.ok (), state (UInt64.ofNat (n.toNat + cpu)) (updated m bytes))
    else ∃ e q, LedgerActions.run Meter.defaults (state n m) (es.map Action.charge) = (.error e, q) := by
  rw [charges]
  let rs := requests Meter.defaults es
  have shape : rs.all (fun r => r.input.isSome == r.expectsInput) = true := congrArg Prod.fst costs
  have valid : ∀ r ∈ rs, r.input.isSome = r.expectsInput := by
    simpa using List.all_eq_true.mp shape
  have c : Meter.cpuTotal rs = cpu := congrArg (fun x => x.2.1) costs
  have b : Meter.memoryTotal rs = bytes := congrArg (fun x => x.2.2) costs
  have iff : (Budget.run (state n m) rs).1 = .ok () ↔ n.toNat + cpu ≤ 100000000 := by
    rw [Meter.run_iff _ _ (by simp [rs, requests, ne]), Meter.Fits, c, b, and_iff_right valid]
    change min (n.toNat + cpu) ceiling ≤ (100000000 : UInt64).toNat ∧
        min (m.net.toNat + bytes) ceiling ≤ m.limit.toNat ↔ _
    rw [show (100000000 : UInt64).toNat = 100000000 by rfl]
    unfold ceiling
    omega
  split
  next h =>
    have ok := iff.mpr h
    obtain ⟨x, y⟩ := Meter.Batch.final_usage ok
    obtain ⟨l, k, f, g⟩ := metadata _ _ ok (UInt64.le_refl _) peak
    rw [c] at x
    rw [b] at y
    have bound : (UInt64.ofNat (n.toNat + cpu)).toNat = n.toNat + cpu :=
      UInt64.toNat_ofNat_of_lt (by change n.toNat + cpu < 18446744073709551616; omega)
    have X : (Budget.run (state n m) rs).2.cpu.net = UInt64.ofNat (n.toNat + cpu) := by
      rw [← UInt64.toNat_inj, x, bound]
      change min (n.toNat + cpu) ceiling = _
      unfold ceiling
      omega
    have Y : (Budget.run (state n m) rs).2.memory.net = saturate (m.net.toNat + bytes) := by
      rw [← UInt64.toNat_inj, y, saturate_spec]; rfl
    have ge : n ≤ UInt64.ofNat (n.toNat + cpu) := by
      rw [UInt64.le_iff_toNat_le, bound]; omega
    change _ = max n _ at f
    rw [X, show max n (UInt64.ofNat (n.toNat + cpu)) = UInt64.ofNat (n.toNat + cpu) by
      simp only [UInt64.max_def, UInt64.le_iff_toNat_le] at *
      split <;> rw [← UInt64.toNat_inj]] at f
    rw [Y] at g
    apply Prod.ext ok
    have mk {a b c d e f : UInt64} (u : a = b) (v : c = d) (w : e = f) :
        Dimension.mk a c e = Dimension.mk b d f := by rw [u,v,w]
    exact congrArg₂ State.mk (mk l X f) (mk k Y g)
  next h =>
    have fail := mt iff.mp h
    change ∃ e q, Budget.run (state n m) rs = (.error e, q)
    cases eq : Budget.run (state n m) rs with
    | mk a q =>
      rw [eq] at fail
      cases a with
      | error e => exact ⟨e, q, rfl⟩
      | ok u => exact False.elim (fail rfl)

theorem both (es : List Event) (n : UInt64) (m : Dimension) (cpu bytes : Nat)
    (ne : es ≠ []) (costs : profile es = (true, cpu, bytes))
    (peak : m.net ≤ m.peak) (room : m.net.toNat + bytes ≤ m.limit.toNat) :
    (n.toNat + cpu ≤ 100000000 →
      LedgerActions.run Meter.defaults (state n m) (es.map Action.charge) = (.ok (), state (UInt64.ofNat (n.toNat + cpu)) (updated m bytes))) ∧
    (¬ n.toNat + cpu ≤ 100000000 → ∃ e q, LedgerActions.run Meter.defaults (state n m) (es.map Action.charge) = (.error e, q)) := by
  have h := phase es n m cpu bytes ne costs peak room
  constructor <;> intro cond
  · rw [ite_eq_left cond] at h; exact h
  · rw [ite_eq_right cond] at h; exact h

end LedgerPhase
#assert_module_standard_axioms
#emit_soroban_theorem_type LedgerPhase.phase
