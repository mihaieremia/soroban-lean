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

/-- An endpoint can inspect any ordered list of keys before and after the
staged edits. An outer none rejects the transaction, even after a successful
ledger write. A returned value may itself contain missing reads. -/
structure Call (κ α β : Type) where
  keys : List κ
  edits : List (Edit κ α)
  finish : List (Option α) → List (Option α) → Option β

variable {β : Type}

def reads (s : LedgerState.State) : List κ → Option (List (Option α))
  | [] => some []
  | k :: ks => do
    let x ← observe schema cell s k
    return x :: (← reads s ks)

omit [DecidableEq κ] in
theorem reads_sound {s : LedgerState.State} (rep : Stored schema cell s v) (ks : List κ) :
    reads schema cell s ks = some (ks.map v) := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [reads, readback schema cell rep, ih]

/-- The caller sees only the committed return value. The original state is
restored on read, write, conversion or endpoint rejection. -/
def invoke (s : LedgerState.State) (c : Call κ α β) : LedgerState.State × Option β :=
  let staged := do
    let before ← reads schema cell s c.keys
    let t ← commit schema cell s c.edits
    let after ← reads schema cell t c.keys
    let result ← c.finish before after
    return (t, some result)
  staged.getD (s, none)

/-- The single bit of host input records whether the batch could be staged.
It does not select the return value or override a rejection by the endpoint. -/
def logical (view : View κ α) (c : Call κ α β) (staged : Bool) : View κ α × Option β :=
  let next := c.edits.foldl update view
  if staged then
    match c.finish (c.keys.map view) (c.keys.map next) with
    | some result => (next, some result)
    | none => (view, none)
  else (view, none)

def Frame (s t : LedgerState.State) : Prop :=
  ∀ q, q ≠ cell.ctx.storage.slot cell.durability (cell.codec.encode cell.key) →
    t.store q = s.store q

theorem invoke_sound {s : LedgerState.State} (rep : Stored schema cell s v) (c : Call κ α β) :
    let actual := invoke schema cell s c
    let model := logical v c (commit schema cell s c.edits).isSome
    Stored schema cell actual.1 model.1 ∧ actual.2 = model.2 ∧ Frame cell s actual.1 ∧
      (actual.2 = none → actual.1 = s) := by
  cases h : commit schema cell s c.edits with
  | none =>
    simp only [invoke, reads_sound schema cell rep, h, logical, Option.isSome,
      Option.bind_eq_bind, Option.bind, Option.getD, Bool.false_eq_true, ↓reduceIte]
    exact ⟨rep, trivial, fun _ _ => rfl, fun _ => trivial⟩
  | some t =>
    obtain ⟨post, frame⟩ := commit_sound schema cell c.edits rep h
    cases r : c.finish (c.keys.map v) (c.keys.map (c.edits.foldl update v)) with
    | none =>
      simp [invoke, reads_sound schema cell rep, h, reads_sound schema cell post, r, logical]
      exact ⟨rep, fun _ _ => rfl⟩
    | some x =>
      simp [invoke, reads_sound schema cell rep, h, reads_sound schema cell post, r, logical]
      exact ⟨post, frame⟩

/-- Each continuation receives the previous committed return or a failure.
Keep every result in chronological order, including failed attempts. -/
abbrev Action (κ α β : Type) := Option β → Call κ α β

def chain (s : LedgerState.State) (prev : Option β) :
    List (Action κ α β) → LedgerState.State × List (Option β)
  | [] => (s, [])
  | f :: fs =>
    let step := invoke schema cell s (f prev)
    let rest := chain step.1 step.2 fs
    (rest.1, step.2 :: rest.2)

def replay (view : View κ α) (prev : Option β) :
    List (Action κ α β) → List Bool → Option (View κ α × List (Option β))
  | [], [] => some (view, [])
  | f :: fs, b :: bs => do
    let step := logical view (f prev) b
    let rest ← replay step.1 step.2 fs bs
    return (rest.1, step.2 :: rest.2)
  | _, _ => none

/-- Readback and the full transcript agree with a logical execution using
only batch availability as host input. No ghost view is consulted by chain. -/
theorem chain_sound {s : LedgerState.State} (rep : Stored schema cell s v)
    (prev : Option β) (xs : List (Action κ α β)) :
    let out := chain schema cell s prev xs
    ∃ bits final, bits.length = xs.length ∧
      replay v prev xs bits = some (final, out.2) ∧
      Stored schema cell out.1 final ∧ Frame cell s out.1 := by
  induction xs generalizing s v prev with
  | nil => exact ⟨[], v, rfl, rfl, rep, fun _ _ => rfl⟩
  | cons f fs ih =>
    obtain ⟨post, result, frame, _⟩ := invoke_sound schema cell rep (f prev)
    obtain ⟨bits, final, len, rest, stored, other⟩ :=
      ih post (invoke schema cell s (f prev)).2
    refine ⟨(commit schema cell s (f prev).edits).isSome :: bits, final,
      by simp [len], ?_, stored, fun q ne => (other q ne).trans (frame q ne)⟩
    simp only [chain, replay, ← result, rest, Option.bind_eq_bind, Option.bind]
    rfl

/-- A protocol monitor can accumulate arbitrary information from the public
transcript. Its invariant may relate this information to the stored records.
The success obligation only applies to calls admitted by the protocol and
accepted by their own finish function. The failure obligation handles stutter. -/
theorem chain_policy {δ : Type} (tick : δ → Option β → δ)
    (policy : View κ α → δ → Prop) (allowed : Call κ α β → Prop)
    (reject : ∀ v d, policy v d → policy v (tick d none))
    (accept : ∀ v d c x, policy v d → allowed c →
      c.finish (c.keys.map v) (c.keys.map (c.edits.foldl update v)) = some x →
      policy (c.edits.foldl update v) (tick d (some x)))
    {s : LedgerState.State} (rep : Stored schema cell s v)
    {d : δ} (start : policy v d) (prev : Option β) (xs : List (Action κ α β))
    (admit : ∀ f ∈ xs, ∀ arg, allowed (f arg)) :
    let out := chain schema cell s prev xs
    ∃ final, Stored schema cell out.1 final ∧ policy final (out.2.foldl tick d) := by
  induction xs generalizing s v prev d with
  | nil => exact ⟨v, rep, start⟩
  | cons f fs ih =>
    obtain ⟨post, result, _, _⟩ := invoke_sound schema cell rep (f prev)
    let step := logical v (f prev) (commit schema cell s (f prev).edits).isSome
    have next : policy step.1 (tick d (invoke schema cell s (f prev)).2) := by
      rw [result]
      unfold step logical
      dsimp only
      split
      · split
        · exact accept v d (f prev) _ start (admit f (by simp) prev) (by assumption)
        · exact reject v d start
      · exact reject v d start
    exact ih post next (invoke schema cell s (f prev)).2
      (fun g hg => admit g (List.mem_cons_of_mem _ hg))

end SorobanLean.SDK.StoredMap
#assert_module_standard_axioms
