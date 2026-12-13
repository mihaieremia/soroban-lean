import SorobanLean.SDK.MapLaws
import SorobanLean.SDK.StorageCodecs

/-! A typed SDK map stored in a ledger cell. The decoder inspects the outer
map only. Individual records are converted at lookup. The representation
predicate supplies the initial key order and successful typed lookups. -/
namespace SorobanLean.SDK.StoredMap
open SorobanLean.Host StorageCodecs
open CollectionAbi (Entries Ordered)

def outer : ValCodec Entries :=
  ValCodec.mkOfRoundtrip RuntimeVal.map
    (fun | .map m => .ok m | _ => .error HostError.unexpectedType) (fun _ => rfl)

structure Schema (κ α : Type) where
  key : KeyCodec κ
  value : ValCodec α

structure Edit (κ α : Type) where
  key : κ
  change : Option α → Option α

abbrev View (κ α : Type) := κ → Option α
abbrev cmp := CollectionAbi.cmp (ε := Empty)

variable {κ α : Type} (schema : Schema κ α)

def Represents (m : Entries) (view : View κ α) : Prop :=
  Ordered m ∧ ∀ k, Map.get cmp schema.value.decode m (schema.key.encode k) = .ok (view k)

def update [DecidableEq κ] (view : View κ α) (e : Edit κ α) : View κ α :=
  fun k => if k = e.key then e.change (view k) else view k

def write (m : Entries) (k : κ) : Option α → Map.Result Empty Entries
  | none => (Map.remove cmp m (schema.key.encode k)).map Prod.snd
  | some v => Map.set cmp m (schema.key.encode k) (schema.value.encode v)

def modify (m : Entries) (e : Edit κ α) : Map.Result Empty Entries := do
  let value ← Map.get cmp schema.value.decode m (schema.key.encode e.key)
  write schema m e.key (e.change value)

variable [DecidableEq κ] {m n : Entries} {v : View κ α}

theorem modify_sound (e : Edit κ α) (rep : Represents schema m v)
    (h : modify schema m e = .ok n) : Represents schema n (update v e) := by
  simp only [modify, rep.2, Bind.bind, Except.bind] at h
  have laws := Map.runtimeComparisonLaws
  cases value : e.change (v e.key) with
  | some x =>
    rw [value, write] at h
    refine ⟨Map.set_ordered laws h, ?_⟩
    intro k
    by_cases eq : k = e.key
    · subst k
      simp only [update, ↓reduceIte, value]
      exact Map.get_after_set_same laws h (schema.value.roundtrip x)
    · rw [Map.get_after_set_other laws rep.1 h (fun same => eq (schema.key.injective same)), rep.2]
      simp [update, eq]
  | none =>
    rw [value, write] at h
    cases removed : Map.remove cmp m (schema.key.encode e.key) with
    | error err => simp [removed, Except.map] at h
    | ok pair =>
      obtain ⟨flag, next⟩ := pair
      simp only [removed, Except.map, Except.ok.injEq] at h
      subst next
      refine ⟨Map.remove_ordered laws rep.1 removed, ?_⟩
      intro k
      by_cases eq : k = e.key
      · subst k
        simp only [update, ↓reduceIte, value]
        exact Map.get_after_remove_same laws rep.1 removed
      · rw [Map.get_after_remove_other laws rep.1 removed (fun same => eq (schema.key.injective same)), rep.2]
        simp [update, eq]

def batch (m : Entries) : List (Edit κ α) → Map.Result Empty Entries
  | [] => .ok m
  | e :: es => do batch (← modify schema m e) es

theorem batch_sound (es : List (Edit κ α)) (rep : Represents schema m v)
    (h : batch schema m es = .ok n) : Represents schema n (es.foldl update v) := by
  induction es generalizing v m with
  | nil => cases h; exact rep
  | cons e es ih =>
    cases first : modify schema m e with
    | error err => simp [batch, first, Bind.bind, Except.bind] at h
    | ok mid =>
      simp only [batch, first, Bind.bind, Except.bind] at h
      exact ih (modify_sound schema e rep first) h

structure Cell (σ : Type) where
  ctx : LedgerState.Context
  durability : Host.Storage.Durability
  codec : KeyCodec σ
  key : σ

variable {σ : Type} (cell : Cell σ)

def load (s : LedgerState.State) :=
  ledgerGet cell.ctx s cell.durability cell.codec outer cell.key

def Stored (s : LedgerState.State) (view : View κ α) : Prop :=
  ∃ m, load cell s = .ok (some m) ∧ Represents schema m view

/-- Missing cells and failed comparisons, conversions or ledger writes abort
the batch. The caller treats none as rollback of the current attempt. -/
def commit (s : LedgerState.State) (es : List (Edit κ α)) : Option LedgerState.State := do
  let some m ← (load cell s).toOption | none
  let n ← (batch schema m es).toOption
  (ledgerSet cell.ctx s cell.durability cell.codec outer cell.key n).toOption

theorem commit_sound {s t : LedgerState.State} (es : List (Edit κ α))
    (rep : Stored schema cell s v) (h : commit schema cell s es = some t) :
    Stored schema cell t (es.foldl update v) ∧
    ∀ q, q ≠ cell.ctx.storage.slot cell.durability (cell.codec.encode cell.key) →
      t.store q = s.store q := by
  obtain ⟨m, read, map⟩ := rep
  cases result : batch schema m es with
  | error err => simp [commit, read, result, Except.toOption] at h
  | ok n =>
    cases put : ledgerSet cell.ctx s cell.durability cell.codec outer cell.key n with
    | error err => simp [commit, read, result, put, Except.toOption] at h
    | ok next =>
      simp [commit, read, result, put, Except.toOption] at h
      subst next
      exact ⟨⟨n, ledgerGet_after_ledgerSet_same _ _ _ _ _ _ _ _ put,
        batch_sound schema es map result⟩, ledgerSet_preserves_other_slot _ _ _ _ _ _ _ _ put⟩

/-- A failed attempt leaves both committed storage and the logical view
unchanged. A successful one applies the whole edit list, in order. -/
def attempt (p : LedgerState.State × View κ α) (es : List (Edit κ α)) :=
  match commit schema cell p.1 es with
  | none => p
  | some t => (t, es.foldl update p.2)

theorem history {s : LedgerState.State} (rep : Stored schema cell s v)
    (xs : List (List (Edit κ α))) :
    let out := xs.foldl (attempt schema cell) (s, v)
    Stored schema cell out.1 out.2 ∧
    ∀ q, q ≠ cell.ctx.storage.slot cell.durability (cell.codec.encode cell.key) →
      out.1.store q = s.store q := by
  induction xs generalizing s v with
  | nil => exact ⟨rep, fun _ _ => rfl⟩
  | cons es xs ih =>
    cases h : commit schema cell s es with
    | none =>
      simp only [List.foldl_cons, attempt, h]
      exact ih rep
    | some t =>
      obtain ⟨next, frame⟩ := commit_sound schema cell es rep h
      obtain ⟨last, rest⟩ := ih next
      simp only [List.foldl_cons, attempt, h]
      exact ⟨last, fun q ne => (rest q ne).trans (frame q ne)⟩

theorem repeated (k : κ) (f g : Option α → Option α) :
    ([Edit.mk k f, Edit.mk k g].foldl update v) k = g (f (v k)) := by
  simp [update]

omit [DecidableEq κ] in
theorem empty : Represents schema [] (fun _ => none) := by
  refine ⟨.nil, fun k => Map.get_missing _ _ _ _ ?_⟩
  apply MapModel.has_missing (index := 0)
  rw [MapModel.find, VectorModel.binarySearchRange]
  rfl

/-- The state transition needs no ghost view at runtime. -/
def execute (s : LedgerState.State) (es : List (Edit κ α)) : LedgerState.State :=
  (commit schema cell s es).getD s

/-- Lift an invariant of the logical records through arbitrary mixed batches.
The step obligation is confined to the selected protocol's allowed batches.
A failed attempt always stutters, even after successful intermediate edits. -/
theorem lift_policy (allowed : List (Edit κ α) → Prop) (policy : View κ α → Prop)
    (step : ∀ v es, policy v → allowed es → policy (es.foldl update v))
    {s : LedgerState.State} (rep : Stored schema cell s v) (start : policy v)
    (xs : List (List (Edit κ α))) (admitted : ∀ es ∈ xs, allowed es) :
    ∃ final, Stored schema cell (xs.foldl (execute schema cell) s) final ∧ policy final := by
  induction xs generalizing s v with
  | nil => exact ⟨v, rep, start⟩
  | cons es xs ih =>
    have tail : ∀ ys ∈ xs, allowed ys := fun ys hy => admitted ys (List.mem_cons_of_mem _ hy)
    rw [List.foldl_cons, execute]
    cases h : commit schema cell s es with
    | none => exact ih rep start tail
    | some t =>
      exact ih (commit_sound schema cell es rep h).1 (step v es start (admitted es (by simp))) tail

/-- Read a typed result from the reloaded map, after the ledger commit. -/
def observe (s : LedgerState.State) (key : κ) : Option (Option α) := do
  let some m ← (load cell s).toOption | none
  (Map.get cmp schema.value.decode m (schema.key.encode key)).toOption

omit [DecidableEq κ] in
theorem readback {s : LedgerState.State} (rep : Stored schema cell s v) (k : κ) :
    observe schema cell s k = some (v k) := by
  obtain ⟨m, read, map⟩ := rep
  simp [observe, read, map.2, Except.toOption]

theorem committed_readback {s t : LedgerState.State} (rep : Stored schema cell s v)
    {es : List (Edit κ α)} (h : commit schema cell s es = some t) (k : κ) :
    observe schema cell t k = some (es.foldl update v k) :=
  readback schema cell (commit_sound schema cell es rep h).1 k

end SorobanLean.SDK.StoredMap
#assert_module_standard_axioms
