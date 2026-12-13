import Projection

namespace HostLookup.Visit
open Aeneas Aeneas.Std SorobanLean.Host SorobanLean.Host.Value SorobanLean.Host.ObjectTable
open srbl_host30.soroban_env_host.host_object

theorem discriminants {f slot v} (h : Represents f slot v) :
    expected (classify slot) = slot.tag := by
  cases h with
  | scalar obj nv nm =>
    cases v <;> first | rfl | (cases ‹IntSign› <;> rfl) |
      (exfalso; exact nm rfl) | (change false = true at obj; contradiction)
  | vector _ | map _ => rfl

theorem callback_agrees {f slot v} (h : Represents f slot v) (x : U64) :
    callback x slot = .ok (if slot.tag = rawTag x.bv then .ok () else .error .invalidValue) := by
  rw [callback, ObjectCodec.get_tag, bind_ok, discriminants h]
  by_cases e : slot.tag = rawTag x.bv <;> simp [e, HostError.invalidValue]

theorem slice_get (xs : Table) (i : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Slot) (alloc.vec.Vec.deref xs) i =
      .ok xs.val[i.val]? := by
  simp [core.slice.Slice.get, core.slice.index.Usize.get, alloc.vec.Vec.deref]

/-- Admitted object words include syntactically legal but absent and
mis-tagged references. In the absent case payload conversion must succeed
to return InvalidInput. Only the diagnostic conversion is abstracted here. -/
theorem access_agrees {xs : Table} {f} (h : Related xs.val f) (x : U64)
    (obj : (rawTag x.bv).isObject = true) (canonical : minor x.bv = 0) :
    access xs x (.ok ()) = .ok ((GuestAbi.check f x.bv).map (fun _ => ())) := by
  rw [access, ObjectCodec.get_handle, bind_ok, relative, bind_ok]
  simp only [GuestAbi.check, obj, canonical, ne_eq, not_true_eq_false, ↓reduceIte, decide_eq_true_eq]
  by_cases rel : (major x.bv).toNat % 2 = 0
  · simp [rel, Except.map]
  · obtain ⟨i, index_ok, index_val⟩ := index ⟨major x.bv⟩
    simp only [rel, ↓reduceIte, index_ok, bind_ok, slice_get, index_val]
    cases hit : xs.val[(major x.bv).toNat / 2]? with
    | none =>
      have missing : f.objects[(major x.bv).toNat / 2]? = none := by
        cases eq : f.objects[(major x.bv).toNat / 2]? with
        | none => rfl
        | some v =>
          obtain ⟨s, idx, _⟩ := (h.lookup_iff _ _).mp eq
          simp [hit] at idx
      rw [missing]
      rfl
    | some s =>
      obtain ⟨v, eq, rep⟩ := h.lookup hit
      simp only [eq, callback_agrees rep x, rep.tag.1]
      split <;> rfl

theorem charge_failed {rates b e next} (borrow : Except HostError Table) (x : U64) (payload : Answer)
    (failure : Budget.charge b (visiting rates) = (.error e, next)) :
    run rates b borrow x payload = .ok (.error e, next) := by
  rw [run, show Budget.charge b (Meter.request rates .VisitObject none) = _ from failure]

theorem borrow_failed {rates b next} (x : U64) (payload : Answer) (e : HostError)
    (paid : Budget.charge b (visiting rates) = (.ok (), next)) :
    run rates b (.error e) x payload = .ok (.error e, next) := by
  rw [run, show Budget.charge b (Meter.request rates .VisitObject none) = _ from paid]

theorem integrity_agrees {rates b next} {xs : Table} {f} (h : Related xs.val f) (x : U64)
    (obj : (rawTag x.bv).isObject = true) (canonical : minor x.bv = 0)
    (paid : Budget.charge b (visiting rates) = (.ok (), next)) :
    run rates b (.ok xs) x (.ok ()) = .ok ((GuestAbi.check f x.bv).map (fun _ => ()), next) := by
  simp only [run, show Budget.charge b (Meter.request rates .VisitObject none) = _ from paid,
    access_agrees h x obj canonical, bind_ok]

theorem payload_failure {rates b next} (xs : Table) (x : U64)
    (paid : Budget.charge b (visiting rates) = (.ok (), next))
    (absolute : (major x.bv).toNat % 2 = 1)
    (missing : xs.val[(major x.bv).toNat / 2]? = none) (e : HostError) :
    run rates b (.ok xs) x (.error e) = .ok (.error e, next) := by
  obtain ⟨i, index_ok, index_val⟩ := index ⟨major x.bv⟩
  simp only [run, show Budget.charge b (Meter.request rates .VisitObject none) = _ from paid,
    access, ObjectCodec.get_handle, bind_ok, relative, absolute, Nat.one_ne_zero, decide_false,
    Bool.false_eq_true, ↓reduceIte, index_ok, slice_get, index_val, missing]

/-- Every guest object admitted by the earlier extraction reaches a real
slot (rather than only a decoded value) and passes the projected visit.
The callback outcome is independent of the diagnostic payload result. -/
theorem admitted_visit {rates b next} {xs : Table} {f} (h : Related xs.val f)
    (x : U64) (v : RuntimeVal) (obj : (rawTag x.bv).isObject = true)
    (admit : GuestAbi.admit f x.bv = .ok v)
    (paid : Budget.charge b (visiting rates) = (.ok (), next)) :
    ∃ (r : Nat) (a : Word) (i : Nat) (slot : Slot),
      location x = .ok (some (true, r)) ∧ f.relative[r]? = some a ∧
      location ⟨a⟩ = .ok (some (false, i)) ∧ xs.val[i]? = some slot ∧
      Represents f slot v ∧
      ∀ payload, run rates b (.ok xs) ⟨a⟩ payload = .ok (.ok (), next) := by
  obtain ⟨_, r, a, i, hr, hit, tag, _, ha, idx, ty⟩ := (lookup f x v obj).mp admit
  obtain ⟨s, found, rep⟩ := (h.lookup_iff i v).mp idx
  refine ⟨r, a, i, s, hr, hit, ha, found, rep, ?_⟩
  intro payload
  simp [location_correct, tag, obj] at ha
  have indexed : xs.val[(major a).toNat / 2]? = some s := by rw [ha.2]; exact found
  obtain ⟨j, index_ok, index_val⟩ := index ⟨major a⟩
  simp only [run, show Budget.charge b (Meter.request rates .VisitObject none) = _ from paid,
    access, ObjectCodec.get_handle, bind_ok, relative, ha.1, Nat.one_ne_zero, decide_false, Bool.false_eq_true,
    ↓reduceIte, index_ok, slice_get, index_val, indexed, callback_agrees rep, rep.tag.1, ty]

end HostLookup.Visit
#assert_module_standard_axioms
#emit_soroban_theorem_type HostLookup.Visit.discriminants
#emit_soroban_theorem_type HostLookup.Visit.callback_agrees
#emit_soroban_theorem_type HostLookup.Visit.slice_get
#emit_soroban_theorem_type HostLookup.Visit.access_agrees
#emit_soroban_theorem_type HostLookup.Visit.charge_failed
#emit_soroban_theorem_type HostLookup.Visit.borrow_failed
#emit_soroban_theorem_type HostLookup.Visit.integrity_agrees
#emit_soroban_theorem_type HostLookup.Visit.payload_failure
#emit_soroban_theorem_type HostLookup.Visit.admitted_visit
