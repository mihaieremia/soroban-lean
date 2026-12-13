import SorobanLean.SDK.ObjectFrame
import SorobanLean.SDK.StructCodec

/-! Composition of the decoded SDK record model with guest word admission.
The actual guest memory layout and production host charges are separate obligations. -/
namespace SorobanLean.SDK.StorageCodecs
open SorobanLean.Host Host.GuestAbi Host.Value

theorem ValCodec.fromGuest_error (c : ValCodec α) {f : Frame} {w : Word} {e : HostError}
    (bad : admit f w = .error e) : c.fromGuest f w = .error e := by
  rw [fromGuest, bad]; rfl

theorem ValCodec.fromGuest_export (c : ValCodec α) (x : α) {f g h : Frame} {w : Word}
    (ok : GuestAbi.encode f (c.encode x) = .ok (w, g)) (ext : Extends g h) :
    c.fromGuest h w = .ok x := by
  rw [fromGuest, ext.admit (encode_admit ok)]
  exact c.roundtrip x

/-- Optional map-backed records need one object slot for Some and none for None. -/
theorem ValCodec.optionMap_export (c : ValCodec α)
    (layout : ∀ x, ∃ entries, c.encode x = .map entries)
    (nonvoid : ∀ x, c.encode x ≠ .void) (f : Frame) (v : Option α) :
    (∃ w g, GuestAbi.encode f ((c.sdkOption nonvoid).encode v) = .ok (w, g) ∧
      Extends f g ∧ ∀ h, Extends g h → (c.sdkOption nonvoid).fromGuest h w = .ok v) ↔
      v = none ∨ (f.objects.length < 2^31 ∧ f.relative.length < 2^31) := by
  have capacity : (∃ w g, GuestAbi.encode f ((c.sdkOption nonvoid).encode v) = .ok (w, g)) ↔
      v = none ∨ (f.objects.length < 2^31 ∧ f.relative.length < 2^31) := by
    cases v with
    | none => exact iff_of_true ⟨_, f, rfl⟩ (.inl rfl)
    | some x =>
      obtain ⟨m, hm⟩ := layout x
      change (∃ w g, GuestAbi.encode f (c.encode x) = .ok (w, g)) ↔ _
      rw [hm]
      have tag : (objectTag (.map m)).isObject = true := by rfl
      simp [GuestAbi.encode, box_success_iff, tag]
  constructor
  · rintro ⟨w, g, ok, _⟩
    exact capacity.mp ⟨w, g, ok⟩
  · intro room
    obtain ⟨w, g, ok⟩ := capacity.mpr room
    exact ⟨w, g, ok, encode_extends ok, fun _ => (c.sdkOption nonvoid).fromGuest_export v ok⟩

def admitWords (f : Frame) : List Word → Except HostError (List RuntimeVal)
  | [] => .ok []
  | w :: ws => do
    let x ← admit f w
    let xs ← admitWords f ws
    return x :: xs

theorem admitWords_export {f g h : Frame} {ws : List Word} {xs : List RuntimeVal}
    (ok : encodeVec f xs = .ok (ws, g)) (ext : Extends g h) :
    admitWords h ws = .ok xs := by
  induction xs generalizing f ws with
  | nil => cases ok; rfl
  | cons x xs ih =>
    rw [encodeVec] at ok
    cases head : encode f x with
    | error e => simp [head, Bind.bind, Except.bind] at ok
    | ok pair =>
      obtain ⟨w, mid⟩ := pair
      cases tail : encodeVec mid xs with
      | error e => simp [head, tail, Bind.bind, Except.bind] at ok
      | ok pair =>
        obtain ⟨words, last⟩ := pair
        simp [head, tail, Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
        obtain ⟨rfl, rfl⟩ := ok
        have first := ((encodeVec_resolves tail).1.trans ext).admit (encode_admit head)
        simp [admitWords, first, ih tail, Bind.bind, Except.bind, Pure.pure, Except.pure]

namespace StructFields

def readWords (s : StructFields α) (f : Frame) (ws : List Word) : Except HostError α :=
  (admitWords f ws).bind s.fromBuffer

theorem readWords_scan (s : StructFields α) (m : SparseScan.Fields)
    (order : s.keys.Pairwise (· < ·)) (sorted : m.Pairwise (fun a b => a.1 < b.1))
    {f g h : Frame} {ws : List Word}
    (ok : encodeVec f (SparseScan.scan s.keys m) = .ok (ws, g)) (ext : Extends g h) :
    s.readWords h ws = s.decode (symbols m) := by
  rw [readWords, admitWords_export ok ext]
  exact s.decode_scan m order sorted

theorem fromBuffer_encode (s : StructFields α) (x : α) :
    s.fromBuffer ((s.encode x).map Prod.snd) = .ok x := by
  induction s with
  | empty => cases x; rfl
  | field k c tail ih =>
    simp [encode, fromBuffer, c.roundtrip, ih, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem readWords_export (s : StructFields α) (x : α) {f g h : Frame} {ws : List Word}
    (ok : encodeVec f ((s.encode x).map Prod.snd) = .ok (ws, g)) (ext : Extends g h) :
    s.readWords h ws = .ok x := by
  rw [readWords, admitWords_export ok ext]
  exact s.fromBuffer_encode x

end StructFields
end SorobanLean.SDK.StorageCodecs

open Lean SorobanLean.Host
macro "derive_soroban_word " codec:ident : command => do
  let rt := mkIdentFrom codec (codec.getId.appendAfter "_word_export")
  let err := mkIdentFrom codec (codec.getId.appendAfter "_word_error")
  `(section
      theorem $rt : ∀ x f g h w,
          GuestAbi.encode f (($codec).encode x) = .ok (w, g) → GuestAbi.Extends g h →
          ($codec).fromGuest h w = .ok x :=
        fun x _ _ _ _ => ($codec).fromGuest_export x
      theorem $err : ∀ f w e, GuestAbi.admit f w = .error e →
          ($codec).fromGuest f w = .error e :=
        fun _ _ _ => ($codec).fromGuest_error
    end)

macro "derive_soroban_field_words " fields:ident : command => do
  let rt := mkIdentFrom fields (fields.getId.appendAfter "_words_export")
  let scan := mkIdentFrom fields (fields.getId.appendAfter "_words_scan")
  `(section
      theorem $rt : ∀ x f g h ws,
          GuestAbi.encodeVec f ((($fields).encode x).map Prod.snd) = .ok (ws, g) →
          GuestAbi.Extends g h → ($fields).readWords h ws = .ok x :=
        fun x _ _ _ _ => ($fields).readWords_export x
      theorem $scan : ∀ (m : SparseScan.Fields) f g h ws,
          m.Pairwise (fun a b => a.1 < b.1) →
          GuestAbi.encodeVec f (SparseScan.scan ($fields).keys m) = .ok (ws, g) →
          GuestAbi.Extends g h → ($fields).readWords h ws =
            ($fields).decode (SorobanLean.SDK.StorageCodecs.StructFields.symbols m) :=
        fun m _ _ _ _ sorted => ($fields).readWords_scan m (by decide) sorted
    end)

macro "derive_soroban_optional_record " codec:ident : command => do
  let rt := mkIdentFrom codec (codec.getId.appendAfter "_optional_capacity")
  `(section
      theorem $rt : ∀ f v,
          (∃ w g, GuestAbi.encode f
            ((($codec).sdkOption (by intro x h; cases h)).encode v) = .ok (w, g) ∧
            GuestAbi.Extends f g ∧ ∀ h, GuestAbi.Extends g h →
              (($codec).sdkOption (by intro x bad; cases bad)).fromGuest h w = .ok v) ↔
          v = none ∨ (f.objects.length < 2^31 ∧ f.relative.length < 2^31) :=
        ($codec).optionMap_export (fun _ => ⟨_, rfl⟩) (by intro x h; cases h)
    end)
#assert_module_standard_axioms
