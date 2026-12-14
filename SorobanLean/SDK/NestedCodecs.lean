import SorobanLean.SDK.ConversionTheorems
import SorobanLean.SDK.CollectionCodecs

/-!
Composition at the decoded boundary. The functions supplied at the leaves
must agree with both codec directions, including exact errors. Collection
decoding here is the eager typed projection, stronger than conversion to
a lazy SDK container handle. It does not model host charges or traps.
-/
namespace SorobanLean.SDK.StorageCodecs
open SorobanLean.Host

namespace NestedCodecs
variable {α κ : Type}

def elements (dec : RuntimeVal → Except HostError α) :
    List RuntimeVal → Except HostError (List α)
  | [] => .ok []
  | v :: tail => do
    let x ← dec v
    let xs ← elements dec tail
    return x :: xs

def vector (dec : RuntimeVal → Except HostError α) : RuntimeVal → Except HostError (List α)
  | .vector vs => elements dec vs
  | _ => .error .unexpectedType

def entries (dk : RuntimeVal → Except HostError κ) (dv : RuntimeVal → Except HostError α) :
    CollectionAbi.Entries → Except HostError (List (κ × α))
  | [] => .ok []
  | (k, v) :: tail => do
    let a ← dk k
    let b ← dv v
    let xs ← entries dk dv tail
    return (a, b) :: xs

def pack (ek : κ → RuntimeVal) (ev : α → RuntimeVal) (xs : List (κ × α)) :=
  xs.map fun p => (ek p.1, ev p.2)

/-- The key codec indexes the dependent ordered domain. Actual conversion
of each key and each value uses the supplied functions. -/
def project (key : ValCodec κ) (ek : κ → RuntimeVal) (ev : α → RuntimeVal)
    (dk : RuntimeVal → Except HostError κ) (dv : RuntimeVal → Except HostError α) :
    RuntimeVal → Except HostError (OrderedMap key α)
  | .map m => do
    let xs ← entries dk dv m
    if valid : OrderedMap.Valid key xs then
      if pack ek ev xs = m then .ok ⟨xs, valid⟩ else .error .unexpectedType
    else .error .unexpectedType
  | _ => .error .unexpectedType

theorem elements_eq (c : ValCodec α) (vs : List RuntimeVal) :
    elements c.decode vs = (ValCodec.list c).decode (.vector vs) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [elements, ih]
    rfl

theorem entries_eq (k : ValCodec κ) (c : ValCodec α) (m : CollectionAbi.Entries) :
    entries k.decode c.decode m = OrderedMap.read k c m := by
  induction m with
  | nil => rfl
  | cons p tail ih =>
    obtain ⟨a, b⟩ := p
    rw [entries, OrderedMap.read, ih]

end NestedCodecs

namespace ValCodec.SDKCorrespondence
open NestedCodecs
variable {c : ValCodec α} {enc : α → RuntimeVal} {dec : RuntimeVal → Except HostError α}
  {key : ValCodec κ} {ek : κ → RuntimeVal} {dk : RuntimeVal → Except HostError κ}

theorem list (h : c.SDKCorrespondence enc dec) :
    (ValCodec.list c).SDKCorrespondence (fun xs => .vector (xs.map enc)) (vector dec) := by
  have he := funext h.encode_eq
  have hd := funext h.decode_eq
  subst enc dec
  constructor
  · intro xs; rfl
  · intro raw
    cases raw <;> first | rfl | exact elements_eq _ _

theorem sdkMap (hk : key.SDKCorrespondence ek dk) (h : c.SDKCorrespondence enc dec) :
    (ValCodec.sdkMap key c).SDKCorrespondence
      (fun xs => .map (pack ek enc xs.val)) (project key ek enc dk dec) := by
  have he := funext h.encode_eq
  have hd := funext h.decode_eq
  have ke := funext hk.encode_eq
  have kd := funext hk.decode_eq
  subst enc dec ek dk
  constructor
  · intro xs; rfl
  · intro raw
    cases raw <;> try rfl
    rename_i m
    rw [project, entries_eq]
    rfl

theorem optionalRows (hk : key.SDKCorrespondence ek dk) (h : c.SDKCorrespondence enc dec)
    (nv : ∀ x, c.encode x ≠ .void) :
    (ValCodec.sdkMap key (ValCodec.list (c.sdkOption nv))).SDKCorrespondence
      (fun xs => .map (pack ek (fun cells => .vector (cells.map (fun x => x.elim .void enc))) xs.val))
      (project key ek (fun cells => .vector (cells.map (fun x => x.elim .void enc))) dk
        (vector (fun v => if v = .void then .ok none else (dec v).map some))) :=
  hk.sdkMap (h.sdkOption nv).list

/-- A malformed element after a valid prefix rejects the projection at
that element, independently of later entries. -/
theorem list_error (h : c.SDKCorrespondence enc dec)
    (prior : List α) (tail : List RuntimeVal) {v : RuntimeVal} {e : HostError}
    (bad : dec v = .error e) :
    (ValCodec.list c).decode (.vector (prior.map enc ++ v :: tail)) = .error e := by
  rw [← h.list.decode_eq, vector]
  induction prior with
  | nil => simp [elements, bad, Bind.bind, Except.bind]
  | cons x xs ih =>
    simp only [List.map_cons, List.cons_append, elements, h.roundtrip, ih, Bind.bind, Except.bind]

theorem optionalRows_error (hk : key.SDKCorrespondence ek dk) (h : c.SDKCorrespondence enc dec)
    (nv : ∀ x, c.encode x ≠ .void) (k : κ) (prior : List (Option α))
    (tail : List RuntimeVal) (remaining : CollectionAbi.Entries)
    {v : RuntimeVal} {e : HostError} (present : v ≠ .void) (bad : dec v = .error e) :
    (ValCodec.sdkMap key (ValCodec.list (c.sdkOption nv))).decode
      (.map ((ek k, .vector (prior.map (fun x => x.elim .void enc) ++ v :: tail)) :: remaining)) =
        .error e := by
  have failed := (h.sdkOption nv).list_error prior tail
    (v := v) (e := e) (by simp [present, bad, Except.map])
  have admitted := hk.roundtrip k
  rw [hk.decode_eq] at admitted
  change OrderedMap.decode key (ValCodec.list (c.sdkOption nv)) (.map ((ek k, .vector (prior.map (fun x => x.elim .void enc) ++ v :: tail)) :: remaining)) = .error e
  rw [OrderedMap.decode, OrderedMap.read, admitted, failed]
  rfl

end ValCodec.SDKCorrespondence

namespace StructFields
variable {α β : Type}

/-- Derive macros use one buffer position per field. This relation
composes independently supplied leaf conversions in declaration layout
order. It applies before casting the nested product to the record. -/
structure BufferCorrespondence (s : StructFields α) (pack : α → List RuntimeVal)
    (unpack : List RuntimeVal → Except HostError α) : Prop where
  pack_eq : ∀ x, pack x = s.values x
  unpack_eq : ∀ vs, unpack vs = s.fromBuffer vs

namespace BufferCorrespondence
variable {s : StructFields α} {pack : α → List RuntimeVal}
    {unpack : List RuntimeVal → Except HostError α}

theorem empty : BufferCorrespondence .empty (fun _ => [])
    (fun | [] => .ok () | _ :: _ => .error .unexpectedType) := by
  constructor
  · intro _; rfl
  · intro vs; cases vs <;> rfl

theorem field (rest : BufferCorrespondence s pack unpack) (name : String)
    {c : ValCodec β} {enc : β → RuntimeVal} {dec : RuntimeVal → Except HostError β}
    (head : c.SDKCorrespondence enc dec) :
    BufferCorrespondence (.field name c s)
      (fun p => enc p.1 :: pack p.2)
      (fun
        | [] => .error .unexpectedType
        | v :: vs => do
          let x ← dec v
          let xs ← unpack vs
          return (x, xs)) := by
  constructor
  · intro p; simp [values, head.encode_eq, rest.pack_eq]
  · intro vs
    cases vs with
    | nil => rfl
    | cons v vs => simp only [fromBuffer, head.decode_eq, rest.unpack_eq]

theorem dense (h : BufferCorrespondence s pack unpack)
    (distinct : (s.keys.map String.toUTF8).Nodup)
    (order : Guest.ascending (s.keys.map String.toUTF8) = true) (x : α) :
    (Guest.makeFields false (s.keys.map String.toUTF8) (pack x)).map
      (fun m => RuntimeVal.map (packed m)) = .ok ((s.codec distinct).encode x) := by
  rw [h.pack_eq]
  exact s.dense_encode_eq distinct order x

theorem sparse (h : BufferCorrespondence s pack unpack)
    (distinct : (s.keys.map String.toUTF8).Nodup)
    (order : Guest.ascending (s.keys.map String.toUTF8) = true) (m : Guest.Fields) :
    (Guest.unpackFields true m (s.keys.map String.toUTF8)).bind unpack =
      (s.codec distinct).decode (.map (packed m)) := by
  rw [funext h.unpack_eq]
  exact s.sparse_decode_eq distinct order m

end BufferCorrespondence
end StructFields
end SorobanLean.SDK.StorageCodecs
#assert_module_standard_axioms
