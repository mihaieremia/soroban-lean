import SorobanLean.Host.GuestAbi
import SorobanLean.Host.Meter

/-!
Absolute object representation for soroban-env-host 30.0.1, host_object.rs
(handle_to_index, index_to_handle, add_host_object, visit_obj_untyped).
Map and vector slots retain the actual absolute Val words. Other payloads
are already decoded. The representation is built one slot at a time, so
nested objects must resolve against a strictly earlier prefix. The relation
does not impose a canonical handle for equal values.

The allocation step models the successful RefCell borrows, enabled normal
meter, and infallible injection cases. It assumes valid scalar payloads
and container order at construction. The 31-bit index bound ensures that
shifting the u32 index does not lose a bit. No claim is made that Rust's
checked_shl enforces this bound. This is a component model, not an
extraction certificate for the production object table or allocator.
-/
namespace SorobanLean.Host.ObjectTable
open GuestAbi Value

inductive Slot where
  | scalar (value : RuntimeVal)
  | vector (words : List Word)
  | map (entries : List (Word × Word))
  deriving Repr

def Slot.tag : Slot → Tag
  | .scalar v => objectTag v
  | .vector _ => 75
  | .map _ => 76

/-- Each position is checked, including repeated occurrences of one handle. -/
inductive Resolves (f : Frame) : List Word → List RuntimeVal → Prop where
  | nil : Resolves f [] []
  | cons {w v ws vs} : check f w = .ok v → Resolves f ws vs →
      Resolves f (w :: ws) (v :: vs)

def pairs (xs : List (α × α)) := xs.flatMap fun p => [p.1, p.2]

inductive Represents (f : Frame) : Slot → RuntimeVal → Prop where
  | scalar {v} : (objectTag v).isObject = true → objectTag v ≠ 75 → objectTag v ≠ 76 →
      Represents f (.scalar v) v
  | vector {ws vs} : Resolves f ws vs → Represents f (.vector ws) (.vector vs)
  | map {ws vs} : Resolves f (pairs ws) (pairs vs) → Represents f (.map ws) (.map vs)

theorem Represents.tag {f s v} (h : Represents f s v) :
    s.tag = objectTag v ∧ s.tag.isObject = true := by
  cases h with
  | scalar h _ _ => exact ⟨rfl, h⟩
  | vector _ | map _ => exact ⟨rfl, rfl⟩

theorem Resolves.persist {f g ws vs} (h : Resolves f ws vs) (ext : Extends f g) :
    Resolves g ws vs := by
  induction h with
  | nil => exact .nil
  | cons ok _ ih => exact .cons (ext.check ok) ih

theorem Represents.persist {f g s v} (h : Represents f s v) (ext : Extends f g) :
    Represents g s v := by
  cases h with
  | scalar a b c => exact .scalar a b c
  | vector r => exact .vector (r.persist ext)
  | map r => exact .map (r.persist ext)

def push (f : Frame) (v : RuntimeVal) : Frame := {f with objects := f.objects ++ [v]}

theorem push_extends (f v) : Extends f (push f v) :=
  ⟨⟨[], by simp [push]⟩, ⟨[v], rfl⟩⟩

/-- The order of construction witnesses the absence of forward references. -/
inductive Related : List Slot → Frame → Prop where
  | empty (rel) : Related [] ⟨[], rel⟩
  | append {xs f s v} : Related xs f → Represents f s v → xs.length < 2^31 →
      Related (xs ++ [s]) (push f v)

theorem Related.length {xs f} (h : Related xs f) : xs.length = f.objects.length := by
  induction h with
  | empty => rfl
  | append _ _ _ ih => simp [push, ih]

theorem Related.lookup {xs f} (h : Related xs f) {i : Nat} {s : Slot}
    (found : xs[i]? = some s) :
    ∃ v, f.objects[i]? = some v ∧ Represents f s v := by
  induction h with
  | empty => simp at found
  | @append xs f slot v prev valid _ ih =>
    by_cases earlier : i < xs.length
    · rw [List.getElem?_append_left earlier] at found
      obtain ⟨x, idx, rep⟩ := ih found
      exact ⟨x, by simpa [push, List.getElem?_append_left (prev.length ▸ earlier :
        i < f.objects.length)] using idx, rep.persist (push_extends _ _)⟩
    · have bound := (List.getElem?_eq_some_iff.mp found).choose
      simp only [List.length_append, List.length_cons, List.length_nil] at bound
      have eq : i = xs.length := by omega
      subst i
      simp at found
      subst s
      exact ⟨v, by simp [prev.length, push], valid.persist (push_extends _ _)⟩

/-- The guest model and raw table agree on both successful and absent
lookups. A type tag check is still required by the caller. -/
theorem Related.lookup_iff {xs f} (h : Related xs f) (i : Nat) (v : RuntimeVal) :
    f.objects[i]? = some v ↔ ∃ s, xs[i]? = some s ∧ Represents f s v := by
  constructor
  · intro hit
    have lt : i < xs.length := h.length.symm ▸ (List.getElem?_eq_some_iff.mp hit).choose
    have idx := List.getElem?_eq_getElem lt
    obtain ⟨y, eq, rep⟩ := h.lookup idx
    rw [hit] at eq
    cases eq
    exact ⟨_, idx, rep⟩
  · rintro ⟨s, idx, rep⟩
    obtain ⟨y, eq, rep'⟩ := h.lookup idx
    suffices v = y by exact this.symm ▸ eq
    have unique {ws a b} (r : Resolves f ws a) (t : Resolves f ws b) : a = b := by
      induction r generalizing b with
      | nil => cases t; rfl
      | cons ok _ ih =>
        cases t with
        | cons ok' _ => simp [Except.ok.inj (ok.symm.trans ok'), ih ‹_›]
    have injective {a b : List (RuntimeVal × RuntimeVal)} (e : pairs a = pairs b) : a = b := by
      induction a generalizing b with
      | nil => cases b <;> simp_all [pairs]
      | cons a as ih =>
        cases b with
        | nil => simp [pairs] at e
        | cons b bs =>
          simp [pairs] at e
          rw [show a = b from Prod.ext e.1 e.2.1, ih e.2.2]
    cases rep <;> cases rep'
    · rfl
    · exact congrArg RuntimeVal.vector (unique ‹_› ‹_›)
    · exact congrArg RuntimeVal.map (injective (unique ‹_› ‹_›))

def absolute (i : Nat) (tag : Tag) :=
  packFields (BitVec.ofNat 32 (i * 2 + 1)) 0 tag

theorem absolute_index {i : Nat} (tag : Tag) (bound : i < 2^31) :
    (major (absolute i tag)).toNat = i * 2 + 1 := by
  simp only [absolute, major_packFields, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem Related.check_iff {xs f} (h : Related xs f) {w : Word} (obj : (rawTag w).isObject = true)
    (v : RuntimeVal) :
    check f w = .ok v ↔ minor w = 0 ∧ (major w).toNat % 2 = 1 ∧
      ∃ s, xs[(major w).toNat / 2]? = some s ∧ s.tag = rawTag w ∧ Represents f s v := by
  constructor
  · intro good
    simp only [check, obj, ↓reduceIte] at good
    split at good
    · contradiction
    split at good
    · contradiction
    cases ix : f.objects[(major w).toNat / 2]? with
    | none => rw [ix] at good; contradiction
    | some x =>
      simp only [ix] at good
      split at good
      · cases good
        obtain ⟨s, idx, rep⟩ := (h.lookup_iff _ _).mp ix
        exact ⟨Decidable.byContradiction (by assumption), by omega, s, idx, rep.tag.1.trans (by assumption), rep⟩
      · contradiction
  · rintro ⟨zero, odd, s, idx, tag, rep⟩
    have decoded := (h.lookup_iff _ _).mpr ⟨s, idx, rep⟩
    simp [check, obj, zero, odd, decoded, rep.tag.1.symm.trans tag]

/-- Rust shifts a u32, then sets the low bit. -/
def rustHandle (i : Nat) : Major := (BitVec.ofNat 32 i <<< 1) ||| 1

theorem rustHandle_eq (i : Nat) : rustHandle i = BitVec.ofNat 32 (i * 2 + 1) := by
  have eq (b : BitVec 32) : b <<< 1 ||| 1 = b * 2 + 1 := by
    rw [BitVec.shiftLeft_eq_mul_twoPow]
    change b * 2 ||| 1 = b * 2 + 1
    have even : 2^1 ∣ (b * 2).toNat := by
      rw [BitVec.toNat_mul, Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 (by decide : 1 ≤ 32))]
      exact Nat.dvd_mul_left _ _
    have bound := (b * 2).isLt
    rw [← BitVec.toNat_inj, BitVec.toNat_or, BitVec.toNat_add]
    obtain ⟨q, hq⟩ := even
    rw [hq, ← Nat.two_pow_add_eq_or_of_lt (by decide : (1 : BitVec 32).toNat < 2 ^ 1)]
    rw [Nat.mod_eq_of_lt]
    change 2 ^ 1 * q + 1 < 2 ^ 32
    omega
  rw [rustHandle, eq, BitVec.ofNat_add, BitVec.ofNat_mul]
  rfl

def allocation (rates : Meter.Schedule) := Meter.request rates .MemAlloc (some 64)
def visiting (rates : Meter.Schedule) := Meter.request rates .VisitObject

/-- Order is index conversion, allocation charge, push. In particular no
slot is pushed when either dimension of the charge fails. -/
def add (rates : Meter.Schedule) (b : Budget.State) (xs : List Slot) (s : Slot) :
    Except HostError Word × List Slot × Budget.State :=
  if xs.length < 2^32 then
    match Budget.charge b (allocation rates) with
    | (.error e, next) => (.error e, xs, next)
    | (.ok (), next) =>
      (.ok (packFields (rustHandle xs.length) 0 s.tag), xs ++ [s], next)
  else (.error (.hostError 8 0), xs, b)

theorem add_failure {rates b xs s e ys next} (fail : add rates b xs s = (.error e, ys, next)) :
    ys = xs ∧
      ((xs.length ≥ 2^32 ∧ e = .hostError 8 0 ∧ next = b) ∨
       (xs.length < 2^32 ∧ Budget.charge b (allocation rates) = (.error e, next) ∧
        e.recoveryCode = none)) := by
  unfold add at fail
  split at fail
  · split at fail
    · cases fail
      exact ⟨rfl, .inr ⟨by assumption, by assumption, Budget.failure_nonrecoverable (by assumption)⟩⟩
    · cases fail
  · cases fail
    exact ⟨rfl, .inl ⟨by omega, rfl, rfl⟩⟩

/-- The allocated word resolves against the new frame. All original references
retain their original meaning, even for equal payloads at distinct indices. -/
theorem add_success {rates b xs f s v next} (table : Related xs f) (valid : Represents f s v)
    (room : xs.length < 2^31) (paid : Budget.charge b (allocation rates) = (.ok (), next)) :
    add rates b xs s = (.ok (absolute xs.length s.tag), xs ++ [s], next) ∧
    Related (xs ++ [s]) (push f v) ∧
    check (push f v) (absolute xs.length s.tag) = .ok v ∧
    (∀ a x, check f a = .ok x → check (push f v) a = .ok x) ∧
    (∀ i t, i < xs.length → absolute i t ≠ absolute xs.length s.tag) := by
  have ext := push_extends f v
  have rel := table.append valid room
  refine ⟨?_, rel, ?_, fun _ _ ok => ext.check ok, ?_⟩
  · simp [add, show xs.length < 2^32 by omega, paid, rustHandle_eq, absolute]
  · have obj : (rawTag (absolute xs.length s.tag)).isObject = true := by
      simpa [absolute] using valid.tag.2
    rw [rel.check_iff obj, absolute_index _ room]
    refine ⟨by simp [absolute], by omega, s, ?_, by simp [absolute], valid.persist ext⟩
    rw [show (xs.length * 2 + 1) / 2 = xs.length by omega]
    simp
  · intro i t prev eq
    have same := congrArg (fun w => (major w).toNat) eq
    simp only [absolute_index _ room, absolute_index _ (show i < 2^31 by omega)] at same
    omega

/-- A raw host visit after the VisitObject charge. Unknown references use
the Value/InvalidInput classification assuming error payload conversion
succeeds. Diagnostic effects of constructing errors are outside this step. -/
def visit (rates : Meter.Schedule) (b : Budget.State) (xs : List Slot) (w : Word) :
    Except HostError Slot × Budget.State :=
  match Budget.charge b (visiting rates) with
  | (.error e, next) => (.error e, next)
  | (.ok (), next) =>
    if (major w).toNat % 2 = 0 then (.error (.hostError 4 7), next)
    else match xs[(major w).toNat / 2]? with
      | none => (.error .invalidValue, next)
      | some slot => (.ok slot, next)

theorem visit_checked {rates b xs f w v next} (table : Related xs f)
    (obj : (rawTag w).isObject = true) (good : check f w = .ok v)
    (paid : Budget.charge b (visiting rates) = (.ok (), next)) :
    ∃ s, visit rates b xs w = (.ok s, next) ∧ s.tag = rawTag w ∧ Represents f s v := by
  obtain ⟨_, odd, s, idx, tag, rep⟩ := (table.check_iff obj v).mp good
  exact ⟨s, by simp [visit, paid, odd, idx], tag, rep⟩

theorem visit_failure {rates b xs w e next}
    (fail : Budget.charge b (visiting rates) = (.error e, next)) :
    visit rates b xs w = (.error e, next) ∧ e.recoveryCode = none :=
  ⟨by simp [visit, fail], Budget.failure_nonrecoverable fail⟩

/-- Absolute slots survive entry to and return from VM frames: a relative
table is local to its frame and does not participate in resolving slots. -/
theorem Related.reframe {xs f} (h : Related xs f) (rel : List Word) :
    Related xs { f with relative := rel } := by
  induction h with
  | empty => exact .empty _
  | @append xs f s v prev rep room ih =>
    have same {ws vs} (r : Resolves f ws vs) :
        Resolves { f with relative := rel } ws vs := by
      induction r with
      | nil => exact .nil
      | cons ok _ rest => exact .cons ok rest
    apply Related.append ih _ room
    cases rep with
    | scalar a b c => exact .scalar a b c
    | vector r => exact .vector (same r)
    | map r => exact .map (same r)

private theorem cpu_mono {a b : List Budget.Request} (sub : a.Sublist b) :
    Meter.cpuTotal a ≤ Meter.cpuTotal b := by
  induction sub with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih =>
    simp only [Meter.cpuTotal, List.map_cons, List.sum_cons] at *
    omega
  | cons_cons _ _ ih =>
    simp only [Meter.cpuTotal, List.map_cons, List.sum_cons] at *
    omega

/-- Under the reference rate schedule and limit, enough CPU to charge 64
bytes per existing slot forces the non-wrapping index bound. The sublist
hypothesis permits unrelated charges throughout the execution trace. -/
theorem default_room {xs : List Slot} {trace : List Budget.Request}
    (charged : (List.replicate xs.length (allocation Meter.defaults)).Sublist trace)
    (fits : Meter.Fits Meter.initial trace) : xs.length < 2^31 := by
  have exactCost (n : Nat) :
      Meter.cpuTotal (List.replicate n (allocation Meter.defaults)) = n * 442 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ]
      change 442 + Meter.cpuTotal _ = _
      rw [ih]
      omega
  have bound := cpu_mono charged
  rw [exactCost] at bound
  have fitsCpu := fits.2.1
  change min (0 + Meter.cpuTotal trace) (2^64 - 1) ≤ 100000000 at fitsCpu
  omega

end SorobanLean.Host.ObjectTable
#assert_module_standard_axioms
