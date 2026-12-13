import SorobanLean.Host.GuestAbi
import SorobanLean.Host.Meter

/-!
VM frame projection of soroban-env-host 30.0.1 src/host_object.rs
relative_to_absolute and absolute_to_relative. Assumes an active VM frame,
successful context borrowing, diagnostics off, ordinary metering, and a
representable Vec allocation. Only the relative table is mutated. The
absolute object check and the argument format check remain separate.

The bridge to GuestAbi.exportVal requires fewer than 2^31 relative entries.
The Rust index conversion first checks u32 representability, then shifts by
one. Its checked_shl checks the shift amount. GuestAbi intentionally restricts
the domain further so that lookup recovers the complete original index.

See experiments/handle-extraction/RelativeBridge.lean for the extracted
object and lookup arithmetic. The surrounding control flow, vector operations
and charge here are Lean models, not a complete host import certificate.
-/
namespace SorobanLean.Host.RelativeTable
open GuestAbi Value

abbrev Location := Option (Bool × Nat)

def locate (w : Word) : Location :=
  if (rawTag w).isObject then
    some (decide (major w &&& 1 = 0), (major w >>> 1).toNat)
  else none

theorem locate_spec (w : Word) : locate w =
    if (rawTag w).isObject then
      some (decide ((major w).toNat % 2 = 0), (major w).toNat / 2)
    else none := by
  have parity : major w &&& 1 = 0 ↔ (major w).toNat % 2 = 0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_and]
    exact (Nat.and_one_is_mod (major w).toNat) ▸ Iff.rfl
  have par : decide (major w &&& 1 = 0) = decide ((major w).toNat % 2 = 0) := decide_eq_decide.mpr parity
  simp only [locate, par, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

def importAt (f : Frame) (w : Word) : Location → Except HostError Word
  | none => .ok w
  | some (false, _) => .error .invalidValue
  | some (true, i) =>
    match f.relative[i]? with
    | some a => if rawTag a = rawTag w then .ok a else .error .invalidValue
    | none => .error .invalidValue

def importWord (f : Frame) (w : Word) := importAt f w (locate w)

theorem import_eq_translate (f : Frame) (w : Word) :
    importWord f w = translate f w := by
  unfold importWord translate
  rw [locate_spec]
  by_cases h : (major w).toNat % 2 = 0 <;>
    cases ht : (rawTag w).isObject <;> simp [h, importAt]
  cases f.relative[(major w).toNat / 2]? <;> rfl

/-- Object has DECLARED_SIZE = 8 in host/declared_size.rs.
charge_heap_alloc::<Object>(1) issues a single MemAlloc request. -/
def debit (rates : Meter.Schedule) (s : Budget.State) :=
  Budget.charge s (Meter.request rates .MemAlloc (some 8))

structure Outcome where
  value : Except HostError Word
  frame : Frame
  budget : Budget.State

def makeRelative (i : Nat) (tag : Tag) : Except HostError Word :=
  if i < 2^32 then .ok (packFields (BitVec.ofNat 32 i <<< 1) 0 tag)
  else .error (.hostError 8 0)

def exportAt (rates : Meter.Schedule) (s : Budget.State) (f : Frame) (w : Word) :
    Location → Outcome
  | none => ⟨.ok w, f, s⟩
  | some (true, _) => ⟨.error (.hostError 2 7), f, s⟩
  | some (false, _) =>
    match debit rates s with
    | (.error e, t) => ⟨.error e, f, t⟩
    | (.ok (), t) =>
      ⟨makeRelative f.relative.length (rawTag w), {f with relative := f.relative ++ [w]}, t⟩

def exportWord (rates : Meter.Schedule) (s : Budget.State) (f : Frame) (w : Word) :=
  exportAt rates s f w (locate w)

theorem makeRelative_spec {i : Nat} (fits : i < 2^32) (tag : Tag) :
    makeRelative i tag = .ok (packFields (BitVec.ofNat 32 (i * 2)) 0 tag) := by
  have shift : BitVec.ofNat 32 i <<< 1 = BitVec.ofNat 32 (i * 2) := by
    rw [← BitVec.toNat_inj, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt fits, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  simp [makeRelative, fits, shift]

theorem export_no_charge (rates : Meter.Schedule) (s : Budget.State) (f : Frame)
    {w : Word} (immediate : (rawTag w).isObject = false) :
    exportWord rates s f w = ⟨.ok w, f, s⟩ := by
  simp [exportWord, locate_spec, immediate, exportAt]

theorem export_wrong_direction (rates : Meter.Schedule) (s : Budget.State) (f : Frame)
    {w : Word} (tag : (rawTag w).isObject = true) (rel : (major w).toNat % 2 = 0) :
    exportWord rates s f w = ⟨.error (.hostError 2 7), f, s⟩ := by
  simp [exportWord, locate_spec, tag, rel, exportAt]

theorem export_failed_debit (rates : Meter.Schedule) (s t : Budget.State) (f : Frame)
    {w : Word} (tag : (rawTag w).isObject = true) (abs : (major w).toNat % 2 ≠ 0)
    {e : HostError} (failed : debit rates s = (.error e, t)) :
    exportWord rates s f w = ⟨.error e, f, t⟩ := by
  simp [exportWord, locate_spec, tag, abs, exportAt, failed]

theorem export_charged (rates : Meter.Schedule) (s t : Budget.State) (f : Frame)
    {w : Word} (tag : (rawTag w).isObject = true) (abs : (major w).toNat % 2 ≠ 0)
    (charged : debit rates s = (.ok (), t)) :
    exportWord rates s f w =
      ⟨makeRelative f.relative.length (rawTag w), {f with relative := f.relative ++ [w]}, t⟩ := by
  simp [exportWord, locate_spec, tag, abs, exportAt, charged]

/-- All absolute exports share one ordered budget transition, including
the failing debit and the pre-conversion append. -/
theorem absolute_outcome (rates : Meter.Schedule) (s : Budget.State) (f : Frame)
    {w : Word} (tag : (rawTag w).isObject = true) (abs : (major w).toNat % 2 ≠ 0) :
    let r := Meter.request rates .MemAlloc (some 8)
    let cpu := r.cpuAfter s
    let memory := r.memoryAfter s
    exportWord rates s f w =
      if cpu.net > s.cpu.limit then ⟨.error (.hostError 7 5), f, {s with cpu}⟩
      else if memory.net > s.memory.limit then ⟨.error (.hostError 7 5), f, ⟨cpu, memory⟩⟩
      else ⟨makeRelative f.relative.length (rawTag w), {f with relative := f.relative ++ [w]},
            ⟨cpu, memory⟩⟩ := by
  intro r cpu memory
  have shape : r.input.isSome = r.expectsInput := rfl
  split
  next over =>
    exact export_failed_debit rates s _ f tag abs (Budget.cpu_failure shape over)
  next ok =>
    have fits := UInt64.not_lt.mp ok
    split
    next over =>
      exact export_failed_debit rates s _ f tag abs (Budget.memory_failure shape fits over)
    next okMem =>
      exact export_charged rates s _ f tag abs
        ((Budget.success_iff s r).mpr ⟨shape, fits, UInt64.not_lt.mp okMem⟩)

def project (o : Outcome) : Except HostError (Word × Frame) :=
  o.value.map fun w => (w, o.frame)

/-- Charges need to fit only for absolute objects. Neither immediate
values nor wrong-direction handles spend the allocation charge. -/
theorem export_eq_exportVal (rates : Meter.Schedule) (s : Budget.State) (f : Frame)
    (w : Word) (room : f.relative.length < 2^31)
    (enough : (rawTag w).isObject = true → (major w).toNat % 2 ≠ 0 →
      ∃ t, debit rates s = (.ok (), t)) :
    project (exportWord rates s f w) = exportVal f w := by
  cases ht : (rawTag w).isObject with
  | false => rw [export_no_charge _ _ _ ht]; simp [project, Except.map, exportVal, ht]
  | true =>
    by_cases hr : (major w).toNat % 2 = 0
    · rw [export_wrong_direction _ _ _ ht hr]; simp [project, Except.map, exportVal, ht, hr]
    · obtain ⟨t, charged⟩ := enough ht hr
      rw [export_charged _ _ _ _ ht hr charged, makeRelative_spec (by omega)]
      simp [project, Except.map, exportVal, ht, hr, room]

/-- A successful export from a frame with room preserves every earlier
translation and recovers the original checked value on argument admission. -/
theorem exported_resolves (rates : Meter.Schedule) (s : Budget.State) (f : Frame)
    (w r : Word) (room : f.relative.length < 2^31)
    (ok : (exportWord rates s f w).value = .ok r) :
    let g := (exportWord rates s f w).frame
    Extends f g ∧ importWord g r = .ok w ∧ admit g r = check f w ∧
      ∀ a b, importWord f a = .ok b → importWord g a = .ok b := by
  have enough : (rawTag w).isObject = true → (major w).toNat % 2 ≠ 0 →
      ∃ t, debit rates s = (.ok (), t) := by
    intro ht ha
    cases charge : debit rates s with
    | mk out t =>
      cases out with
      | error e => rw [export_failed_debit _ _ _ _ ht ha charge] at ok; contradiction
      | ok _ => exact ⟨t, rfl⟩
  have h := (export_eq_exportVal rates s f w room enough).symm
  simp only [project, ok, Except.map] at h
  have ext := export_extends h
  simp only [import_eq_translate]
  exact ⟨ext, (export_translate h).1, export_admit h, fun _ _ prev => ext.translate prev⟩

end SorobanLean.Host.RelativeTable

#assert_module_standard_axioms
