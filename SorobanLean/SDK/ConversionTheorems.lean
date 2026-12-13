import SorobanLean.Host.Guest
import SorobanLean.SDK.StructCodec

/-!
Reusable conversion laws at the decoded value boundary. A successful decode
can accept extra fields or default absent fields. It identifies a unique
canonical encoding without asserting the input was already canonical.
The external functions in SDKCorrespondence require separate proofs for
their implementations, including their failure behavior.
-/
namespace SorobanLean.SDK.StorageCodecs
open SorobanLean.Host

namespace ValCodec
variable {α β : Type} (c : ValCodec α)

/-- Retain the decoder's precise error, or re-encode its typed output. -/
def normalize (raw : RuntimeVal) : Except HostError RuntimeVal :=
  (c.decode raw).map c.encode

def ValidRepresentation (raw : RuntimeVal) (x : α) : Prop :=
  c.normalize raw = .ok (c.encode x)

theorem decode_valid {raw : RuntimeVal} {x : α} (h : c.decode raw = .ok x) :
    c.ValidRepresentation raw x := by
  unfold ValidRepresentation normalize
  rw [h]
  rfl

theorem encode_valid (x : α) : c.ValidRepresentation (c.encode x) x :=
  c.decode_valid (c.roundtrip x)

theorem valid_iff_decode {raw : RuntimeVal} {x : α} :
    c.ValidRepresentation raw x ↔ c.decode raw = .ok x := by
  refine ⟨?_, c.decode_valid⟩
  unfold ValidRepresentation normalize
  cases h : c.decode raw with
  | error e => simp [Except.map]
  | ok y => exact fun he => congrArg Except.ok (c.injective (Except.ok.inj he))

theorem valid_unique {raw : RuntimeVal} {x y : α}
    (hx : c.ValidRepresentation raw x) (hy : c.ValidRepresentation raw y) : x = y :=
  c.injective (Except.ok.inj (hx.symm.trans hy))

theorem normalize_error_iff {raw : RuntimeVal} {e : HostError} :
    c.normalize raw = .error e ↔ c.decode raw = .error e := by
  unfold normalize
  cases c.decode raw <;> simp [Except.map]

theorem normalize_idempotent (raw : RuntimeVal) :
    (c.normalize raw).bind c.normalize = c.normalize raw := by
  unfold normalize
  cases c.decode raw <;> simp [Except.map, Except.bind, c.roundtrip]

theorem canonical_iff (raw : RuntimeVal) :
    c.normalize raw = .ok raw ↔ ∃ x, c.encode x = raw := by
  constructor
  · unfold normalize
    cases c.decode raw with
    | error e => simp [Except.map]
    | ok x => exact fun h => ⟨x, Except.ok.inj h⟩
  · rintro ⟨x, rfl⟩
    exact c.encode_valid x

/-- A single instantiation supplies model laws for generated custom types. -/
theorem representation_theorems :
    (∀ x, c.decode (c.encode x) = .ok x) ∧ Function.Injective c.encode ∧
    (∀ raw x, c.decode raw = .ok x → c.ValidRepresentation raw x) ∧
    (∀ raw e, c.normalize raw = .error e ↔ c.decode raw = .error e) :=
  ⟨c.roundtrip, c.injective, fun _ _ => c.decode_valid, fun _ _ => c.normalize_error_iff⟩

/-- These equalities concern total encoders and fallible decoders at the
decoded boundary. Any resource, admission, or ABI conditions needed to reach
that boundary must still be justified by the caller. -/
structure SDKCorrespondence (sdkEncode : α → RuntimeVal)
    (sdkDecode : RuntimeVal → Except HostError α) : Prop where
  encode_eq : ∀ x, sdkEncode x = c.encode x
  decode_eq : ∀ raw, sdkDecode raw = c.decode raw

namespace SDKCorrespondence
variable {c} {enc : α → RuntimeVal} {dec : RuntimeVal → Except HostError α}

theorem roundtrip (h : c.SDKCorrespondence enc dec) (x : α) : dec (enc x) = .ok x := by
  rw [h.encode_eq, h.decode_eq, c.roundtrip]

theorem injective (h : c.SDKCorrespondence enc dec) : Function.Injective enc := by
  intro x y he
  rw [h.encode_eq, h.encode_eq] at he
  exact c.injective he

theorem valid_iff_decode (h : c.SDKCorrespondence enc dec) {raw : RuntimeVal} {x : α} :
    c.ValidRepresentation raw x ↔ dec raw = .ok x := by
  rw [h.decode_eq, c.valid_iff_decode]

theorem error_iff (h : c.SDKCorrespondence enc dec) {raw : RuntimeVal} {e : HostError} :
    dec raw = .error e ↔ c.normalize raw = .error e := by
  rw [h.decode_eq, c.normalize_error_iff]

/-- Lift field-layout correspondence to the generated record constructor
and projection. The projection must preserve every record exactly. -/
theorem iso (h : c.SDKCorrespondence enc dec)
    (construct : α → β) (fields : β → α) (leftInv : ∀ b, construct (fields b) = b) :
    (c.iso construct fields leftInv).SDKCorrespondence
      (fun x => enc (fields x)) (fun v => (dec v).map construct) :=
  ⟨fun x => h.encode_eq (fields x), fun v => congrArg (Except.map construct) (h.decode_eq v)⟩

/-- An SDK Option uses Void for absence, hence the non-void premise. -/
theorem sdkOption (h : c.SDKCorrespondence enc dec) (nonvoid : ∀ x, c.encode x ≠ .void) :
    (c.sdkOption nonvoid).SDKCorrespondence
      (fun x => x.elim .void enc)
      (fun v => if v = .void then .ok none else (dec v).map some) := by
  have he : enc = c.encode := funext h.encode_eq
  have hd : dec = c.decode := funext h.decode_eq
  subst enc dec
  exact ⟨fun _ => rfl, fun _ => rfl⟩

end SDKCorrespondence
end ValCodec

namespace StructFields
variable {α : Type} (s : StructFields α)

/-- A sparse field scan can decode a noncanonical map. The model
normalizes the result to the generated layout, even with extra keys. -/
theorem scan_valid_iff (distinct : (s.keys.map String.toUTF8).Nodup)
    (m : SparseScan.Fields) (order : s.keys.Pairwise (· < ·))
    (sorted : m.Pairwise (fun a b => a.1 < b.1)) (x : α) :
    (s.codec distinct).ValidRepresentation (.map (symbols m)) x ↔
      s.fromBuffer (SparseScan.scan s.keys m) = .ok x := by
  rw [ValCodec.valid_iff_decode, s.decode_scan m order sorted]
  rfl

theorem scan_error_iff (distinct : (s.keys.map String.toUTF8).Nodup)
    (m : SparseScan.Fields) (order : s.keys.Pairwise (· < ·))
    (sorted : m.Pairwise (fun a b => a.1 < b.1)) (e : HostError) :
    (s.codec distinct).normalize (.map (symbols m)) = .error e ↔
      s.fromBuffer (SparseScan.scan s.keys m) = .error e := by
  rw [ValCodec.normalize_error_iff, s.decode_scan m order sorted]
  rfl

/-!
The SDK 30 derive_struct expansion writes a dense map_new_from_slices
and reads it with sparse_map_unpack_to_slice. We relate the two operations
at Guest's decoded boundary, which assumes successful metering, admitted
values, validated symbols and completed memory translations.
-/

def packed (m : Guest.Fields) : Entries :=
  m.map (fun p => (.symbol p.1, p.2))

theorem read_packed (k : String) (m : Guest.Fields) :
    read k (packed m) = (m.lookup k.toUTF8).getD .void := by
  induction m with
  | nil => rfl
  | cons p tail ih =>
    obtain ⟨q,v⟩ := p
    by_cases h : k.toUTF8 = q
    · subst q; simp [read, packed, List.lookup]
    · have diff : RuntimeVal.symbol k.toUTF8 ≠ RuntimeVal.symbol q :=
        fun e => h (RuntimeVal.symbol.inj e)
      simp only [read, packed, List.map_cons, List.lookup,
        beq_eq_false_iff_ne.mpr diff, beq_eq_false_iff_ne.mpr h]
      exact ih

def values : {α : Type} → StructFields α → α → List RuntimeVal
  | _, .empty, _ => []
  | _, .field _ c tail, x => c.encode x.1 :: values tail x.2

theorem values_length (x : α) : (s.values x).length = s.keys.length := by
  induction s with
  | empty => rfl
  | field _ _ _ ih => simp [values, keys, ih]

theorem packed_values (x : α) :
    packed ((s.keys.map String.toUTF8).zip (s.values x)) = s.encode x := by
  induction s with
  | empty => rfl
  | field _ _ _ ih =>
    simp only [keys, List.map_cons, values, List.zip_cons_cons, encode]
    exact congrArg (List.cons _) (ih x.2)

def denseEncode (x : α) : Guest.Result RuntimeVal :=
  (Guest.makeFields false (s.keys.map String.toUTF8) (s.values x)).map
    (fun m => RuntimeVal.map (packed m))

theorem dense_encode_eq (distinct : (s.keys.map String.toUTF8).Nodup)
    (order : Guest.ascending (s.keys.map String.toUTF8) = true) (x : α) :
    s.denseEncode x = .ok ((s.codec distinct).encode x) := by
  have keep : ∀ l : Guest.Fields, l.filter (fun _ => true) = l :=
    fun _ => List.filter_eq_self.mpr (by simp)
  simp [denseEncode, Guest.makeFields, values_length, order, Except.map, keep,
    packed_values, codec, ValCodec.mkOfRoundtrip]

def sparseDecode (m : Guest.Fields) : Guest.Result α := do
  let vals ← Guest.unpackFields true m (s.keys.map String.toUTF8)
  s.fromBuffer vals

theorem sparse_decode_eq (distinct : (s.keys.map String.toUTF8).Nodup)
    (order : Guest.ascending (s.keys.map String.toUTF8) = true) (m : Guest.Fields) :
    s.sparseDecode m = (s.codec distinct).decode (.map (packed m)) := by
  simp [sparseDecode, Guest.unpackFields, order, Bind.bind, Except.bind,
    codec, ValCodec.mkOfRoundtrip]
  clear order distinct
  induction s with
  | empty => rfl
  | field _ _ _ ih =>
    simp only [keys, List.map_cons, fromBuffer, decode, read_packed, ih, Function.comp_apply]

theorem dense_sparse_roundtrip (distinct : (s.keys.map String.toUTF8).Nodup)
    (order : Guest.ascending (s.keys.map String.toUTF8) = true) (x : α) :
    (Guest.makeFields false (s.keys.map String.toUTF8) (s.values x)).bind
      s.sparseDecode = .ok x := by
  have he := s.dense_encode_eq distinct order x
  unfold denseEncode at he
  cases h : Guest.makeFields false (s.keys.map String.toUTF8) (s.values x) with
  | error e => simp [h, Except.map] at he
  | ok m =>
    rw [h] at he
    have hm : RuntimeVal.map (packed m) = (s.codec distinct).encode x := Except.ok.inj he
    change s.sparseDecode m = _
    rw [s.sparse_decode_eq distinct order, hm, ValCodec.roundtrip]

end StructFields
end SorobanLean.SDK.StorageCodecs
open Lean
/-- Derive independently auditable statements for a concrete model codec.
These lemmas make no claims about the source or host implementation. -/
macro "derive_soroban_codec " codec:ident : command => do
  let rt := mkIdentFrom codec (codec.getId.appendAfter "_roundtrip")
  let inj := mkIdentFrom codec (codec.getId.appendAfter "_injective")
  let valid := mkIdentFrom codec (codec.getId.appendAfter "_decode_valid")
  let err := mkIdentFrom codec (codec.getId.appendAfter "_normalize_error")
  `(section
      theorem $rt : ∀ x, ($codec).decode (($codec).encode x) = .ok x :=
        ($codec).roundtrip
      theorem $inj : Function.Injective ($codec).encode := ($codec).injective
      theorem $valid : ∀ raw x, ($codec).decode raw = .ok x →
          ($codec).ValidRepresentation raw x :=
        fun _ _ => ($codec).decode_valid
      theorem $err : ∀ raw e, ($codec).normalize raw = .error e ↔
          ($codec).decode raw = .error e :=
        fun _ _ => ($codec).normalize_error_iff
    end)

/-- Derive the dense-write and sparse-read bridge for a concrete field
schema. Duplicate or out-of-order keys cannot pass the order proofs. -/
macro "derive_soroban_struct " schema:ident : command => do
  let enc := mkIdentFrom schema (schema.getId.appendAfter "_dense_encode")
  let dec := mkIdentFrom schema (schema.getId.appendAfter "_sparse_decode")
  let rt := mkIdentFrom schema (schema.getId.appendAfter "_dense_sparse_roundtrip")
  `(section
      theorem $enc : ∀ x, ($schema).denseEncode x =
          .ok ((($schema).codec (by decide)).encode x) :=
        ($schema).dense_encode_eq (by decide) (by decide)
      theorem $dec : ∀ m, ($schema).sparseDecode m =
          (($schema).codec (by decide)).decode
            (.map (SorobanLean.SDK.StorageCodecs.StructFields.packed m)) :=
        ($schema).sparse_decode_eq (by decide) (by decide)
      theorem $rt : ∀ x,
          (SorobanLean.Host.Guest.makeFields false (($schema).keys.map String.toUTF8)
            (($schema).values x)).bind ($schema).sparseDecode = .ok x :=
        ($schema).dense_sparse_roundtrip (by decide) (by decide)
    end)

#assert_module_standard_axioms
