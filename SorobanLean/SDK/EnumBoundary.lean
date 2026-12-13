import SorobanLean.SDK.EnumCodec
import SorobanLean.Host.Guest

/-!
Symbol-discriminated contract enums at the SDK 30 TryFromVal boundary.
The relevant paths are derive_enum.rs, Env::symbol_index_in_strs and
host 30.0.1 host.rs::symbol_index_in_{strs,linear_memory}.

The outer Except records the cause of an SDK panic or guest host failure.
The inner Option records success or the SDK's single ConversionError.
Arguments must be admitted, the supplied cases must describe the codec,
and traversals, comparisons and conversions must be sufficiently funded.
The payload decoder must be total up to ConversionError. A nested call
that itself can abort needs a further boundary proof. No final VM trap
classification, Rust panic representation, or exact charges are inferred.
-/

namespace SorobanLean.SDK.StorageCodecs.EnumBoundary
open SorobanLean.Host

inductive Target where
  | native
  | wasm
  deriving DecidableEq, Repr

def Target.unknown : Target → HostError
  | .native => .hostError 8 2
  | .wasm => .hostError 8 3

def lookup (target : Target) (cases : List ByteArray) (tag : ByteArray) :
    Except HostError Nat :=
  match SymbolCodec.firstIndex tag cases with
  | some i => .ok i
  | none => .error target.unknown

/-- Cases are the complete macro-generated CASES array, in declaration order.
Only a nonempty vector with a leading symbol reaches the host lookup. -/
def dispatch (codec : ValCodec α) (index : ByteArray → Except HostError Nat)
    (raw : RuntimeVal) : Except HostError (Option α) :=
  match raw with
  | .vector (.symbol tag :: _) => do
    let _ ← index tag
    return (codec.decode raw).toOption
  | _ => .ok none

def decode (target : Target) (codec : ValCodec α) (cases : List ByteArray)
    (raw : RuntimeVal) : Except HostError (Option α) :=
  dispatch codec (lookup target cases) raw

def guest (codec : ValCodec α) (mem : ByteArray) (pos count : UInt32)
    (raw : RuntimeVal) : Except HostError (Option α) :=
  dispatch codec (fun tag => Guest.symbolIndex mem tag pos count) raw

theorem unknown (t : Target) (c : ValCodec α) {names : List ByteArray}
    {tag : ByteArray} (h : tag ∉ names) (payload : List RuntimeVal) :
    decode t c names (.vector (.symbol tag :: payload)) = .error t.unknown := by
  simp [decode, dispatch, lookup, SymbolCodec.first_index_missing.mpr h,
    Bind.bind, Except.bind]

theorem known (t : Target) (c : ValCodec α) {names : List ByteArray}
    {tag : ByteArray} (h : tag ∈ names) (payload : List RuntimeVal) :
    decode t c names (.vector (.symbol tag :: payload)) =
      .ok (c.decode (.vector (.symbol tag :: payload))).toOption := by
  cases hi : SymbolCodec.firstIndex tag names with
  | none => exact (SymbolCodec.first_index_missing.mp hi h).elim
  | some i => simp [decode, dispatch, lookup, hi, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem roundtrip (t : Target) (c : ValCodec α) (names : List ByteArray) (x : α)
    (shape : ∃ tag values, c.encode x = .vector (.symbol tag :: values) ∧ tag ∈ names) :
    decode t c names (c.encode x) = .ok (some x) := by
  obtain ⟨tag, values, he, hm⟩ := shape
  rw [he, known t c hm, ← he, c.roundtrip]
  rfl

theorem guest_lookup {mem : ByteArray} {pos count : UInt32} {names : List ByteArray}
    (scan : Guest.slices mem pos count = .ok names) (tag : ByteArray) :
    Guest.symbolIndex mem tag pos count = lookup .wasm names tag := by
  unfold Guest.symbolIndex
  rw [scan]
  cases hi : SymbolCodec.firstIndex tag names <;>
    simp [lookup, hi, Target.unknown, Bind.bind, Except.bind, Pure.pure, Except.pure] <;> rfl

theorem guest_eq (c : ValCodec α) {mem : ByteArray} {pos count : UInt32}
    {names : List ByteArray} (scan : Guest.slices mem pos count = .ok names)
    (raw : RuntimeVal) : guest c mem pos count raw = decode .wasm c names raw := by
  unfold guest decode
  rw [funext (guest_lookup scan)]

theorem guest_failure (c : ValCodec α) {mem : ByteArray} {pos count : UInt32}
    {e : HostError} (scan : Guest.slices mem pos count = .error e)
    (tag : ByteArray) (payload : List RuntimeVal) :
    guest c mem pos count (.vector (.symbol tag :: payload)) = .error e := by
  simp [guest, dispatch, Guest.symbolIndex, scan, Bind.bind, Except.bind]

/-- The SDK macro selects an arm by numeric index. The index used here
comes from the host lookup, not from the model's tag parser. -/
def byIndex {ι : Type} {args : ι → Type} (order : List ι)
    (payload : ∀ i, VariantArgs (args i))
    (index : ByteArray → Except HostError Nat)
    (raw : RuntimeVal) : Except HostError (Option (Sigma args)) :=
  match raw with
  | .vector (.symbol tag :: values) => do
    let j ← index tag
    match order[j]? with
    | none => return none
    | some i => return ((payload i).decode values).toOption.map (Sigma.mk i)
  | _ => .ok none

def namesOf {ι : Type} (tags : VariantTags ι) (order : List ι) : List ByteArray :=
  order.map fun i => (tags.name i).toUTF8

/-- Only indices found by the host are dispatched. Even when a table
contains duplicate entries the first matching arm identifies the parser's
chosen variant. This follows from the left inverse on VariantTags. -/
theorem index_matches {ι : Type} (tags : VariantTags ι) (order : List ι)
    (tag : ByteArray) (j : Nat)
    (found : SymbolCodec.firstIndex tag (namesOf tags order) = some j) :
    order[j]? = tags.parse tag := by
  obtain ⟨bound, eq, _⟩ := SymbolCodec.first_index_found.mp found
  have hj : j < order.length := by simpa [namesOf] using bound
  simp only [namesOf, List.getElem_map] at eq
  rw [← eq, tags.roundtrip, List.getElem?_eq_getElem hj]

theorem byIndex_eq {ι : Type} {args : ι → Type} (t : Target)
    (tags : VariantTags ι) (order : List ι)
    (payload : ∀ i, VariantArgs (args i)) (raw : RuntimeVal) :
    byIndex order payload (lookup t (namesOf tags order)) raw =
      decode t (ValCodec.taggedEnum tags payload) (namesOf tags order) raw := by
  unfold byIndex decode dispatch
  split
  · rename_i tag values
    cases found : SymbolCodec.firstIndex tag (namesOf tags order) with
    | none => simp [lookup, found, Bind.bind, Except.bind]
    | some j =>
      have idx := index_matches tags order tag j found
      have hj := (SymbolCodec.first_index_found.mp found).choose
      have bound : j < order.length := by simpa [namesOf] using hj
      rw [List.getElem?_eq_getElem bound] at idx
      simp only [lookup, found, Bind.bind, Except.bind, List.getElem?_eq_getElem bound,
        ValCodec.taggedEnum, ValCodec.mkOfRoundtrip, ← idx, Pure.pure, Except.pure]
      cases (payload order[j]).decode values <;> rfl
  · rfl

theorem guest_byIndex {ι : Type} {args : ι → Type} (tags : VariantTags ι)
    (order : List ι) (payload : ∀ i, VariantArgs (args i))
    {mem : ByteArray} {pos count : UInt32}
    (scan : Guest.slices mem pos count = .ok (namesOf tags order)) (raw : RuntimeVal) :
    byIndex order payload (fun tag => Guest.symbolIndex mem tag pos count) raw =
      decode .wasm (ValCodec.taggedEnum tags payload) (namesOf tags order) raw := by
  rw [funext (guest_lookup scan), byIndex_eq]

theorem decode_iso (t : Target) (c : ValCodec α) (names : List ByteArray)
    (build : α → β) (view : β → α) (leftInv : ∀ b, build (view b) = b)
    (raw : RuntimeVal) :
    decode t (c.iso build view leftInv) names raw =
      (decode t c names raw).map (Option.map build) := by
  unfold decode dispatch
  split
  · rename_i tag values
    cases hi : lookup t names tag <;>
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure,
        ValCodec.iso, ValCodec.mkOfRoundtrip, Except.map]
    cases c.decode (.vector (.symbol tag :: values)) <;> rfl
  · rfl

end SorobanLean.SDK.StorageCodecs.EnumBoundary
#assert_module_standard_axioms
