import SorobanLean.Host.SparseScan
import SorobanLean.SDK.StorageCodecs

namespace SorobanLean.SDK.StorageCodecs
open SorobanLean.Host

/-- soroban-env-common 30 option.rs uses Void for None and no outer tag.
The non-void condition rules out ambiguous Some values. -/
def ValCodec.sdkOption (c : ValCodec α) (nonvoid : ∀ x, c.encode x ≠ .void) :
    ValCodec (Option α) :=
  mkOfRoundtrip
    (fun x => x.elim .void c.encode)
    (fun v => if v = .void then .ok none else (c.decode v).map some)
    (fun
      | none => by simp
      | some x => by simp [nonvoid x, c.roundtrip, Except.map])

/-- Named fields in SDK macro order. The caller supplies valid sorted symbols
and admitted host maps. Sparse unpack projects by key, defaulting to Void.
Host allocation, charging and guest memory are outside this decoded layer. -/
inductive StructFields : Type → Type 1 where
  | empty : StructFields Unit
  | field (key : String) (codec : ValCodec α) (tail : StructFields β) :
      StructFields (α × β)

namespace StructFields
abbrev Entries := List (RuntimeVal × RuntimeVal)

def keys : StructFields α → List String
  | .empty => []
  | .field k _ tail => k :: tail.keys

def encode : StructFields α → α → Entries
  | .empty, _ => []
  | .field k c tail, x => (.symbol k.toUTF8, c.encode x.1) :: tail.encode x.2

def read (k : String) (m : Entries) : RuntimeVal :=
  (m.lookup (.symbol k.toUTF8)).getD .void

def decode : StructFields α → Entries → Except HostError α
  | .empty, _ => .ok ()
  | .field k c tail, m => do
    let x ← c.decode (read k m)
    let xs ← tail.decode m
    return (x, xs)

theorem congr_read (s : StructFields α) (m n : Entries)
    (h : ∀ k ∈ s.keys, read k m = read k n) : s.decode m = s.decode n := by
  induction s with
  | empty => rfl
  | field k c tail ih =>
    simp only [keys, List.mem_cons] at h
    rw [decode, decode, h k (.inl rfl), ih (fun q hq => h q (.inr hq))]

theorem roundtrip (s : StructFields α) (distinct : (s.keys.map String.toUTF8).Nodup)
    (x : α) : s.decode (s.encode x) = .ok x := by
  induction s with
  | empty => rfl
  | field k c tail ih =>
    simp only [keys, List.map_cons, List.nodup_cons] at distinct
    rw [encode, decode]
    have frame : tail.decode ((.symbol k.toUTF8, c.encode x.1) :: tail.encode x.2) =
        tail.decode (tail.encode x.2) := by
      apply congr_read
      intro q hq
      have ne : q.toUTF8 ≠ k.toUTF8 :=
        fun e => distinct.1 (List.mem_map.mpr ⟨q, hq, e⟩)
      have diff : RuntimeVal.symbol q.toUTF8 ≠ RuntimeVal.symbol k.toUTF8 :=
        fun e => ne (RuntimeVal.symbol.inj e)
      simp only [read, List.lookup, beq_eq_false_iff_ne.mpr diff]
    rw [frame, ih distinct.2]
    simp [read, List.lookup, c.roundtrip, Bind.bind, Except.bind, Pure.pure, Except.pure]

def codec (s : StructFields α) (distinct : (s.keys.map String.toUTF8).Nodup) :
    ValCodec α :=
  ValCodec.mkOfRoundtrip (fun x => .map (s.encode x))
    (fun | .map m => s.decode m | _ => .error HostError.unexpectedType)
    (s.roundtrip distinct)

def symbols (m : SparseScan.Fields) : Entries :=
  m.map (fun p => (.symbol p.1.toUTF8, p.2))

theorem read_symbols (k : String) (m : SparseScan.Fields) :
    read k (symbols m) = (m.lookup k).getD .void := by
  induction m with
  | nil => rfl
  | cons p tail ih =>
    obtain ⟨q,v⟩ := p
    by_cases h : k = q
    · subst k; simp [read, symbols, List.lookup]
    · have diff : RuntimeVal.symbol k.toUTF8 ≠ RuntimeVal.symbol q.toUTF8 :=
        fun e => h (String.toByteArray_inj.mp (RuntimeVal.symbol.inj e))
      simp only [read, symbols, List.map_cons, List.lookup,
        beq_eq_false_iff_ne.mpr diff, beq_eq_false_iff_ne.mpr h]
      exact ih

/-- Conversion of the values buffer written by sparse_map_unpack_to_slice. -/
def fromBuffer : StructFields α → List RuntimeVal → Except HostError α
  | .empty, [] => .ok ()
  | .field _ c tail, v :: vs => do
    let x ← c.decode v
    let xs ← tail.fromBuffer vs
    return (x, xs)
  | .empty, _ :: _ => .error HostError.unexpectedType
  | .field _ _ _, [] => .error HostError.unexpectedType

theorem decode_scan (s : StructFields α) (m : SparseScan.Fields)
    (order : s.keys.Pairwise (· < ·)) (sorted : m.Pairwise (fun a b => a.1 < b.1)) :
    s.fromBuffer (SparseScan.scan s.keys m) = s.decode (symbols m) := by
  rw [SparseScan.correct _ _ order sorted]
  clear order sorted
  induction s with
  | empty => rfl
  | field k c tail ih =>
    change fromBuffer _ (((m.lookup k).getD .void) :: SparseScan.project tail.keys m) = _
    rw [fromBuffer, decode, read_symbols, ih]

end StructFields
end SorobanLean.SDK.StorageCodecs
#assert_module_standard_axioms
