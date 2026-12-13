import SorobanLean.SDK.NestedMap
import SorobanLean.SDK.StoredMap

/-!
Preservation for a typed map of maps, including one persisted as a single ledger entry.
A row is converted at lookup and a missing row defaults to an empty map. A leaf
conversion error aborts a read-modify-write. Edits read the current value in sequence.
There is no assumption of disjoint keys or of a nonempty value type.

The abstraction observes leaf lookups only. In particular it cannot distinguish
a missing row from an empty row. It requires successful initial lookups on typed
keys, ordered entries, and faithful supplied key/value codecs. Ledger writes use
the decoded ledger model. Theorems about failed batches concern the caller's
choice to discard tentative updates and make no claim about resource charges.
-/
namespace SorobanLean.SDK.NestedPreservation

open SorobanLean.Host StorageCodecs
open CollectionAbi (Entries Ordered)

structure Schema (ι κ α : Type) where
  outer : KeyCodec ι
  inner : KeyCodec κ
  leaf : ValCodec α

structure Edit (ι κ α : Type) where
  key : ι × κ
  change : Option α → α

abbrev View (ι κ α : Type) := ι × κ → Option α

variable {ι κ α : Type} (schema : Schema ι κ α)

def encode (p : ι × κ) :=
  (schema.outer.encode p.1, schema.inner.encode p.2)

theorem encode_injective : Function.Injective (encode schema) := by
  intro p q eq
  exact Prod.ext (schema.outer.injective (congrArg Prod.fst eq))
    (schema.inner.injective (congrArg Prod.snd eq))

def read (m : Entries) (p : ι × κ) : Map.Result Empty (Option α) :=
  NestedMap.get schema.leaf.decode m (schema.outer.encode p.1) (schema.inner.encode p.2)

def write (m : Entries) (p : ι × κ) (value : α) : Map.Result Empty Entries :=
  NestedMap.set m (schema.outer.encode p.1) (schema.inner.encode p.2) (schema.leaf.encode value)

def modify (m : Entries) (e : Edit ι κ α) : Map.Result Empty Entries := do
  let old ← read schema m e.key
  write schema m e.key (e.change old)

def batch (m : Entries) : List (Edit ι κ α) → Map.Result Empty Entries
  | [] => .ok m
  | e :: es => do batch (← modify schema m e) es

def Represents (m : Entries) (v : View ι κ α) : Prop :=
  Ordered m ∧ NestedMap.OrderedRows m ∧ ∀ p, read schema m p = .ok (v p)

variable {m n : Entries} {v : View ι κ α} {p q : ι × κ} {x : α}

theorem read_after_write_same (h : write schema m p x = .ok n) :
    read schema n p = .ok (some x) :=
  NestedMap.get_after_set_same h (schema.leaf.roundtrip x)

theorem read_after_write_other (order : Ordered m) (rows : NestedMap.OrderedRows m)
    (h : write schema m p x = .ok n) (diff : q ≠ p) :
    read schema n q = read schema m q :=
  NestedMap.get_after_set_other order rows h
    (fun eq => diff (encode_injective schema eq))

theorem read_failure (e : Edit ι κ α) {err}
    (h : read schema m e.key = .error err) :
    modify schema m e = .error err := by
  rw [modify, h]
  rfl

private theorem empty_read (decoder : RuntimeVal → Except δ α) (key : RuntimeVal) :
    Map.get NestedMap.compareKey decoder [] key = .ok none := by
  apply Map.get_missing
  apply MapModel.has_missing (index := 0)
  rw [MapModel.find, VectorModel.binarySearchRange]
  rfl

theorem empty : Represents schema [] (fun _ => none) := by
  have row : ∀ i, NestedMap.row [] i = .ok [] := by
    intro i
    rw [NestedMap.row, empty_read]
    rfl
  refine ⟨.nil, ?_, ?_⟩
  · intro i r h
    rw [row] at h
    cases h
    exact .nil
  · intro p
    rw [read, NestedMap.get, row]
    exact empty_read _ _

variable [DecidableEq ι] [DecidableEq κ]

def update (view : View ι κ α) (e : Edit ι κ α) : View ι κ α :=
  fun p => if p = e.key then some (e.change (view p)) else view p

theorem modify_sound (e : Edit ι κ α) (rep : Represents schema m v)
    (h : modify schema m e = .ok n) : Represents schema n (update v e) := by
  simp only [modify, rep.2.2, Bind.bind, Except.bind] at h
  refine ⟨NestedMap.set_ordered h, NestedMap.set_ordered_rows rep.1 rep.2.1 h, ?_⟩
  intro k
  by_cases same : k = e.key
  · subst k
    simpa only [update, ↓reduceIte] using read_after_write_same schema h
  · rw [read_after_write_other schema rep.1 rep.2.1 h same, rep.2.2]
    simp [update, same]

theorem batch_sound (es : List (Edit ι κ α)) (rep : Represents schema m v)
    (h : batch schema m es = .ok n) : Represents schema n (es.foldl update v) := by
  induction es generalizing v m with
  | nil => cases h; exact rep
  | cons e es ih =>
    cases first : modify schema m e with
    | error err => simp [batch, first, Bind.bind, Except.bind] at h
    | ok mid =>
      simp only [batch, first, Bind.bind, Except.bind] at h
      exact ih (modify_sound schema e rep first) h

/-- A common capacity bound for the outer map and every successfully
converted row. A single leaf edit increases either size by at most one. -/
def Bounded (entries : Entries) (size : Nat) : Prop :=
  entries.length ≤ size ∧ ∀ i r, NestedMap.row entries i = .ok r → r.length ≤ size

omit [DecidableEq ι] [DecidableEq κ] in
theorem modify_available (e : Edit ι κ α) (rep : Represents schema m v)
    {size : Nat} (bound : Bounded m size) (room : size + 1 < 2^32) :
    ∃ n, modify schema m e = .ok n ∧ Bounded n (size + 1) := by
  let i := schema.outer.encode e.key.1
  let j := schema.inner.encode e.key.2
  have found : ∃ r, NestedMap.row m i = .ok r := by
    have readOk := rep.2.2 e.key
    cases row : NestedMap.row m i with
    | ok r => exact ⟨r, rfl⟩
    | error err =>
      change NestedMap.get schema.leaf.decode m i j = .ok _ at readOk
      simp [NestedMap.get, row, Bind.bind, Except.bind] at readOk
  obtain ⟨r, row⟩ := found
  have innerBound := bound.2 i r row
  have outerBound := bound.1
  let x := e.change (v e.key)
  obtain ⟨nextRow, innerPut, innerSize⟩ := StoredMap.write_available
    ⟨schema.inner, schema.leaf⟩ (rep.2.1 i r row) (by omega) e.key.2 (some x)
  obtain ⟨next, outerPut, outerSize⟩ := StoredMap.write_available
    ⟨schema.outer, StoredMap.outer⟩ rep.1 (by omega) e.key.1 (some nextRow)
  change Map.set NestedMap.compareKey m i (.map nextRow) = .ok next at outerPut
  have written : NestedMap.set m i j (schema.leaf.encode x) = .ok next :=
    NestedMap.set_spec.mpr ⟨r, nextRow, row, innerPut, outerPut⟩
  refine ⟨next, ?_, by omega, ?_⟩
  · rw [modify, rep.2.2]
    exact written
  · intro q a h
    by_cases same : q = i
    · rw [same, NestedMap.row_written outerPut] at h
      cases h
      omega
    · rw [NestedMap.row_frame rep.1 written same] at h
      have := bound.2 q a h
      omega

theorem batch_available (es : List (Edit ι κ α)) (rep : Represents schema m v)
    {size : Nat} (bound : Bounded m size) (room : size + es.length < 2^32) :
    ∃ n, batch schema m es = .ok n ∧ Bounded n (size + es.length) := by
  induction es generalizing m v size with
  | nil => exact ⟨m, rfl, bound⟩
  | cons e es ih =>
    rw [List.length_cons] at room
    obtain ⟨mid, step, small⟩ := modify_available schema e rep bound (by omega)
    obtain ⟨last, ok, len⟩ := ih (modify_sound schema e rep step) small (by omega)
    refine ⟨last, ?_, ?_⟩
    · rw [batch, step]
      exact ok
    · rw [List.length_cons, show size + (es.length + 1) = size + 1 + es.length by omega]
      exact len

theorem repeated (f g : Option α → α) (rep : Represents schema m v)
    (h : batch schema m [⟨p, f⟩, ⟨p, g⟩] = .ok n) :
    read schema n p = .ok (some (g (some (f (v p))))) := by
  simpa [update] using (batch_sound schema _ rep h).2.2 p

theorem batch_frame (es : List (Edit ι κ α)) (rep : Represents schema m v)
    (h : batch schema m es = .ok n) (diff : ∀ e ∈ es, q ≠ e.key) :
    read schema n q = read schema m q := by
  rw [(batch_sound schema es rep h).2.2, rep.2.2]
  suffices keep : ∀ w : View ι κ α, es.foldl update w q = w q by rw [keep]
  clear h
  induction es with
  | nil => intro; rfl
  | cons e es ih =>
    intro w
    rw [List.foldl_cons, ih (fun a ha => diff a (List.mem_cons_of_mem _ ha))]
    simp [update, diff e (by simp)]

/-- A field projection is unchanged whenever each edit respects it on
existing records. Insertions at other keys are unrestricted. -/
theorem field_frame {β : Type} (field : α → β) (es : List (Edit ι κ α))
    (keep : ∀ e ∈ es, ∀ a, field (e.change (some a)) = field a)
    (rep : Represents schema m v) (h : batch schema m es = .ok n) (old : v q = some x) :
    ∃ y, read schema n q = .ok (some y) ∧ field y = field x := by
  rw [(batch_sound schema es rep h).2.2]
  clear h rep
  induction es generalizing v x with
  | nil => exact ⟨x, by simp [old], rfl⟩
  | cons e es ih =>
    have tail : ∀ a ∈ es, ∀ b, field (a.change (some b)) = field b :=
      fun a ha => keep a (List.mem_cons_of_mem _ ha)
    rw [List.foldl_cons]
    by_cases same : q = e.key
    · obtain ⟨y, result, eq⟩ := ih tail (v := update v e) (x := e.change (some x))
        (by simp only [update, ite_eq_left same, old])
      exact ⟨y, result, eq.trans (keep e (by simp) x)⟩
    · exact ih tail (v := update v e) (x := x) (by simp [update, same, old])

variable {σ : Type} (cell : StoredMap.Cell σ) {s t : LedgerState.State}

def Stored (state : LedgerState.State) (view : View ι κ α) : Prop :=
  ∃ m, StoredMap.load cell state = .ok (some m) ∧ Represents schema m view

inductive Failure where
  | missing
  | load (e : HostError)
  | edit (e : Map.Error Empty)
  | save (e : HostError)

/-- A batch acts on the loaded map object and persists the resulting object
once. A missing ledger cell is a distinct error from a missing inner row. -/
def commit (state : LedgerState.State) (es : List (Edit ι κ α)) :
    Except Failure LedgerState.State :=
  match StoredMap.load cell state with
  | .error e => .error (.load e)
  | .ok none => .error .missing
  | .ok (some raw) =>
    match batch schema raw es with
    | .error e => .error (.edit e)
    | .ok next =>
      (ledgerSet cell.ctx state cell.durability cell.codec StoredMap.outer cell.key next).mapError
        Failure.save

theorem commit_sound (es : List (Edit ι κ α)) (rep : Stored schema cell s v)
    (h : commit schema cell s es = .ok t) :
    Stored schema cell t (es.foldl update v) ∧
    ∀ slot, slot ≠ cell.ctx.storage.slot cell.durability (cell.codec.encode cell.key) →
      t.store slot = s.store slot := by
  obtain ⟨m, load, start⟩ := rep
  cases edits : batch schema m es with
  | error err => simp [commit, load, edits] at h
  | ok raw =>
    cases put : ledgerSet cell.ctx s cell.durability cell.codec StoredMap.outer cell.key raw with
    | error err => simp [commit, load, edits, put, Except.mapError] at h
    | ok next =>
      simp [commit, load, edits, put, Except.mapError] at h
      subst next
      exact ⟨⟨raw, ledgerGet_after_ledgerSet_same _ _ _ _ _ _ _ _ put,
        batch_sound schema es start edits⟩, ledgerSet_preserves_other_slot _ _ _ _ _ _ _ _ put⟩

/-- Capacity for every attempted insertion and write access to the loaded
cell suffice for a decoded ledger commit. No successful edit is assumed. -/
theorem commit_available (es : List (Edit ι κ α))
    (load : StoredMap.load cell s = .ok (some m)) (rep : Represents schema m v)
    {size : Nat} (bound : Bounded m size) (room : size + es.length < 2^32)
    (access : StoredMap.Writable cell) :
    ∃ t raw, commit schema cell s es = .ok t ∧ StoredMap.load cell t = .ok (some raw) ∧
      Represents schema raw (es.foldl update v) ∧ Bounded raw (size + es.length) := by
  obtain ⟨raw, ok, small⟩ := batch_available schema es rep bound room
  obtain ⟨t, put, _⟩ := ledgerSet_ok_of_enforce cell.ctx s cell.durability cell.codec
    StoredMap.outer cell.key raw access
  exact ⟨t, raw, by simp [commit, load, ok, put, Except.mapError],
    ledgerGet_after_ledgerSet_same _ _ _ _ _ _ _ _ put,
    batch_sound schema es rep ok, small⟩

theorem committed_readback (es : List (Edit ι κ α)) (rep : Stored schema cell s v)
    (h : commit schema cell s es = .ok t) :
    ∃ raw, StoredMap.load cell t = .ok (some raw) ∧
      ∀ k, read schema raw k = .ok (es.foldl update v k) := by
  obtain ⟨raw, load, after⟩ := (commit_sound schema cell es rep h).1
  exact ⟨raw, load, after.2.2⟩

def execute (state : LedgerState.State) (es : List (Edit ι κ α)) :=
  match commit schema cell state es with
  | .error _ => state
  | .ok next => next

theorem lift_policy (allowed : List (Edit ι κ α) → Prop) (policy : View ι κ α → Prop)
    (step : ∀ view es, policy view → allowed es → policy (es.foldl update view))
    (rep : Stored schema cell s v) (start : policy v)
    (xs : List (List (Edit ι κ α))) (admitted : ∀ es ∈ xs, allowed es) :
    let last := xs.foldl (execute schema cell) s
    (∃ final, Stored schema cell last final ∧ policy final) ∧
      ∀ slot, slot ≠ cell.ctx.storage.slot cell.durability (cell.codec.encode cell.key) →
        last.store slot = s.store slot := by
  induction xs generalizing s v with
  | nil => exact ⟨⟨v, rep, start⟩, fun _ _ => rfl⟩
  | cons es xs ih =>
    have tail : ∀ ys ∈ xs, allowed ys := fun ys hy => admitted ys (List.mem_cons_of_mem _ hy)
    simp only [List.foldl_cons, execute]
    cases h : commit schema cell s es with
    | error err => exact ih rep start tail
    | ok next =>
      obtain ⟨nextRep, frame⟩ := commit_sound schema cell es rep h
      obtain ⟨final, rest⟩ := ih nextRep (step v es start (admitted es (by simp))) tail
      exact ⟨final, fun slot ne => (rest slot ne).trans (frame slot ne)⟩

end SorobanLean.SDK.NestedPreservation

#assert_module_standard_axioms
