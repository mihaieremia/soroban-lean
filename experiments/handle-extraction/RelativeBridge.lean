import Lookup
import SorobanLean.Host.RelativeTable
import SorobanLean.Host.ObjectTable

/-!
Run after check.py with LEAN_PATH including its output directory,
admission/30.0.1 and object-codec/30.0.1, from aeneas-bridge via
lake env lean ../experiments/handle-extraction/RelativeBridge.lean.
The pinned production object conversion, parity and index calculations
feed both control flows. The table, frame access, export index construction,
allocation charge and error paths remain modeled. Extraction and platform
assumptions of Lookup apply.
-/
namespace HostLookup
open Aeneas Aeneas.Std SorobanLean.Host SorobanLean.Host.RelativeTable

theorem extracted_location (x : U64) : location x = .ok (locate x.bv) := by
  rw [location_correct, locate_spec]

def importFromVM (f : GuestAbi.Frame) (x : U64) :
    Result (Except HostError Value.Word) := do
  let addr ← location x
  .ok (importAt f x.bv addr)

def exportToVM (rates : Meter.Schedule) (s : Budget.State) (f : GuestAbi.Frame)
    (x : U64) : Result Outcome := do
  let addr ← location x
  .ok (exportAt rates s f x.bv addr)

theorem import_agrees (f : GuestAbi.Frame) (x : U64) :
    importFromVM f x = .ok (GuestAbi.translate f x.bv) := by
  rw [importFromVM, extracted_location, bind_ok, ← import_eq_translate]
  rfl

theorem export_agrees (rates : Meter.Schedule) (s : Budget.State)
    (f : GuestAbi.Frame) (x : U64) :
    exportToVM rates s f x = .ok (exportWord rates s f x.bv) := by
  rw [exportToVM, extracted_location, bind_ok]
  rfl

theorem roundtrip (rates : Meter.Schedule) (s : Budget.State)
    (f : GuestAbi.Frame) (x : U64) (o : Outcome) (w : Value.Word)
    (room : f.relative.length < 2^31)
    (exported : exportToVM rates s f x = .ok o) (returned : o.value = .ok w) :
    GuestAbi.Extends f o.frame ∧ importFromVM o.frame ⟨w⟩ = .ok (.ok x.bv) ∧
      GuestAbi.admit o.frame w = GuestAbi.check f x.bv := by
  rw [export_agrees, Result.ok.injEq] at exported
  subst o
  obtain ⟨ext, tr, admit, _⟩ := exported_resolves rates s f x.bv w room returned
  rw [import_eq_translate] at tr
  exact ⟨ext, (import_agrees _ _).trans (congrArg Result.ok tr), admit⟩

open SorobanLean.Host.Value SorobanLean.Host.ObjectTable

/-- Eliminate decoded table lookup in favor of a physical slot and its
prefix-checked nested absolute handles. Location and Val admission use
the extracted functions on both sides of the relative indirection. -/
theorem raw_lookup {xs f} (table : Related xs f) (x : U64) (v : RuntimeVal)
    (obj : (rawTag x.bv).isObject = true) :
    GuestAbi.admit f x.bv = .ok v ↔ srbl_abi.good x = .ok true ∧
      ∃ (r : Nat) (a : Word) (i : Nat),
        location x = .ok (some (true, r)) ∧ f.relative[r]? = some a ∧
        rawTag a = rawTag x.bv ∧ minor a = 0 ∧
        location ⟨a⟩ = .ok (some (false, i)) ∧
        ∃ s, xs[i]? = some s ∧ Represents f s v ∧ s.tag = rawTag a := by
  rw [lookup f x v obj]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨r, a, i, l, hit, t, z, p, idx, tag⟩
    obtain ⟨s, found, rep⟩ := (table.lookup_iff _ _).mp idx
    exact ⟨r, a, i, l, hit, t, z, p, s, found, rep, rep.tag.1.trans tag⟩
  · rintro ⟨r, a, i, l, hit, t, z, p, s, found, rep, tag⟩
    exact ⟨r, a, i, l, hit, t, z, p, (table.lookup_iff _ _).mpr ⟨s, found, rep⟩,
      rep.tag.1.symm.trans tag⟩

/-- Successful add -> visit -> VM export -> import preserves the full
nested value and both tables. Resource hypotheses use consecutive states
with distinct 64-byte, VisitObject, and 8-byte requests. -/
theorem allocated_roundtrip {rates b b₁ b₂ b₃ xs f s v}
    (table : Related xs f) (rep : Represents f s v)
    (room : xs.length < 2^31) (guestRoom : f.relative.length < 2^31)
    (alloc : Budget.charge b (allocation rates) = (.ok (), b₁))
    (visitPaid : Budget.charge b₁ (visiting rates) = (.ok (), b₂))
    (exportPaid : debit rates b₂ = (.ok (), b₃)) :
    let a := absolute xs.length s.tag
    let g := push f v
    let h := { g with relative := f.relative ++ [a] }
    ObjectTable.add rates b xs s = (.ok a, xs ++ [s], b₁) ∧
    visit rates b₁ (xs ++ [s]) a = (.ok s, b₂) ∧
    Related (xs ++ [s]) h ∧
    ∃ w, exportToVM rates b₂ g ⟨a⟩ = .ok ⟨.ok w, h, b₃⟩ ∧
      importFromVM h ⟨w⟩ = .ok (.ok a) ∧ GuestAbi.admit h w = .ok v := by
  obtain ⟨added, rel, checked, _, _⟩ := add_success table rep room alloc
  have obj : (rawTag (absolute xs.length s.tag)).isObject = true := by
    simpa [absolute] using rep.tag.2
  have odd : (major (absolute xs.length s.tag)).toNat % 2 ≠ 0 := by
    rw [absolute_index _ room]
    omega
  have exportEq := export_charged rates b₂ b₃ (push f v) obj odd exportPaid
  rw [makeRelative_spec (show (push f v).relative.length < 2^32 by
    change f.relative.length < 2^32
    omega)] at exportEq
  have exp := (export_agrees rates b₂ (push f v) ⟨absolute xs.length s.tag⟩).trans
    (congrArg Result.ok exportEq)
  have tri := roundtrip rates b₂ (push f v) ⟨absolute xs.length s.tag⟩ _ _ guestRoom exp rfl
  refine ⟨added, ?_, rel.reframe _, _, exp, tri.2.1, tri.2.2.trans checked⟩
  simp [visit, visitPaid, absolute_index _ room, show (xs.length * 2 + 1) / 2 = xs.length by omega]

end HostLookup
#assert_module_standard_axioms
#emit_soroban_theorem_type HostLookup.extracted_location
#emit_soroban_theorem_type HostLookup.import_agrees
#emit_soroban_theorem_type HostLookup.export_agrees
#emit_soroban_theorem_type HostLookup.roundtrip
#emit_soroban_theorem_type HostLookup.raw_lookup
#emit_soroban_theorem_type HostLookup.allocated_roundtrip
