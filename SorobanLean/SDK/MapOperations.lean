import SorobanLean.SDK.StoredMap
import SorobanLean.SDK.CollectionCodecs

/-!
Decoded Soroban SDK 30.0.0 map operations (src/map.rs, src/iter.rs).
The host map is an immutable ordered entry list. The abstraction assumes
valid handles in one environment, successful admission, and sufficient
budget. In particular it excludes native comparison across environments,
which converts both operands to ScVal. These are SDK model lemmas, not
claims about the compiled host or the generated Rust codecs.
-/
namespace SorobanLean.SDK.Map
open SorobanLean.Host
open SorobanLean.Host.MapModel (Entries KeyCompare)
open StorageCodecs

/-- The SDK's single-environment object comparison on decoded maps. -/
def compareObjects (a b : CollectionAbi.Entries) : Ordering :=
  ValueOrder.compareValues (.map a) (.map b)

theorem compareObjects_eq (a b : CollectionAbi.Entries) :
    compareObjects a b = .eq ↔ a = b := by
  simp [compareObjects]

theorem compareObjects_lt_trans {a b c : CollectionAbi.Entries}
    (ab : compareObjects a b = .lt) (bc : compareObjects b c = .lt) :
    compareObjects a c = .lt :=
  ValueOrder.compareValues_lt_trans _ _ _ ab bc

theorem compareObjects_swap (a b : CollectionAbi.Entries) :
    (compareObjects a b).swap = compareObjects b a :=
  ValueOrder.compareValues_swap _ _

section Cardinality

variable {cmp : KeyCompare κ ε} {before after : Entries κ ν} {key : κ} {value : ν}

/-- A successful set grows the map by exactly one iff the key was absent. -/
theorem set_cardinality (updated : set cmp before key value = .ok after) :
    ∃ present : Bool, contains_key cmp before key = .ok present ∧
      after.length = before.length + (if present then 0 else 1) ∧ after.length < 2^32 := by
  have put := set_iff_put.mp updated
  have bound := (MapModel.put_preserves_order put).1
  cases h : MapModel.find cmp before key with
  | error _ => simp [MapModel.put, h, Bind.bind, Except.bind] at put
  | ok r =>
    cases r with
    | found i =>
      refine ⟨true, ?_, ?_, bound⟩
      · rw [contains_key, MapModel.has_found h]; rfl
      · simp [(MapModel.put_replaces h put).2.1]
    | missing i =>
      refine ⟨false, ?_, (MapModel.put_inserts h put).2.2.1, bound⟩
      rw [contains_key, MapModel.has_missing h]; rfl

theorem remove_unchecked_cardinality (removed : remove_unchecked cmp before key = .ok after) :
    after.length + 1 = before.length ∧ after.length < 2^32 := by
  change Except.mapError Error.host (MapModel.del cmp before key) = _ at removed
  cases h : MapModel.find cmp before key with
  | error _ => simp [MapModel.del, h, Bind.bind, Except.bind, Except.mapError] at removed
  | ok r =>
    cases r with
    | missing i => simp [MapModel.del_missing h, Except.mapError] at removed
    | found i =>
      have deleted : MapModel.del cmp before key = .ok after := by
        cases d : MapModel.del cmp before key <;> simp_all [Except.mapError]
      refine ⟨(MapModel.del_removes h deleted).2.2.1, ?_⟩
      simp only [MapModel.del, h, Bind.bind, Except.bind] at deleted
      obtain ⟨len, _, rfl⟩ := (MapModel.from_sorted_spec _ _ _).mp deleted
      exact len

theorem remove_cardinality {flag : Option Unit}
    (removed : remove cmp before key = .ok (flag, after)) :
    after.length + (if flag.isSome then 1 else 0) = before.length := by
  cases h : contains_key cmp before key with
  | error _ => simp [remove, h, Bind.bind, Except.bind] at removed
  | ok present =>
    cases present with
    | false =>
      simp only [remove, h, Bind.bind, Except.bind, Bool.false_eq_true, ↓reduceIte,
        Pure.pure, Except.pure] at removed
      cases removed
      rfl
    | true =>
      cases d : remove_unchecked cmp before key with
      | error _ => simp [remove, h, d, Bind.bind, Except.bind] at removed
      | ok next =>
        simp only [remove, h, Bind.bind, Except.bind, ↓reduceIte, d,
          Pure.pure, Except.pure] at removed
        cases removed
        exact (remove_unchecked_cardinality d).1
end Cardinality

section Construction
variable {κ α : Type} (schema : StoredMap.Schema κ α)

/-- Apply IntoVal to each pair in array order. The model uses total codecs. -/
def fromTypedArray (pairs : List (κ × α)) : Result Empty CollectionAbi.Entries :=
  from_array StoredMap.cmp (pairs.map fun p => (schema.key.encode p.1, schema.value.encode p.2))

/-- The last assignment to a key is visible even if earlier entries used that key. -/
def lastAssignment [DecidableEq κ] (pairs : List (κ × α)) : StoredMap.View κ α :=
  pairs.foldl (fun view p query => if query = p.1 then some p.2 else view query) (fun _ => none)

theorem fromTypedArray_spec [DecidableEq κ] (pairs : List (κ × α)) (fits : pairs.length < 2^32) :
    ∃ m, fromTypedArray schema pairs = .ok m ∧ m.length ≤ pairs.length ∧
      StoredMap.Represents schema m (lastAssignment pairs) := by
  suffices ∀ xs : List (κ × α), xs.length < 2^32 →
      ∃ m, fromTypedArray schema xs.reverse = .ok m ∧ m.length ≤ xs.length ∧
        StoredMap.Represents schema m (lastAssignment xs.reverse) by
    simpa using this pairs.reverse (by simpa using fits)
  intro xs
  induction xs with
  | nil => exact fun _ => ⟨[], rfl, Nat.le_refl _, StoredMap.empty schema⟩
  | cons p xs ih =>
    intro size
    rw [List.length_cons] at size
    obtain ⟨m, hm, len, rep⟩ := ih (by omega)
    obtain ⟨n, hn, bound⟩ := StoredMap.write_available schema rep.1 (by omega) p.1 (some p.2)
    have step : StoredMap.modify schema m ⟨p.1, fun _ => some p.2⟩ = .ok n := by
      simp only [StoredMap.modify, rep.2, Bind.bind, Except.bind]
      exact hn
    rw [List.reverse_cons]
    refine ⟨n, ?_, by rw [List.length_cons]; omega, ?_⟩
    · unfold fromTypedArray at *
      rw [List.map_append, List.map_singleton, from_array_snoc, hm]
      exact hn
    · simp only [lastAssignment, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have h := StoredMap.modify_sound schema _ rep step
      unfold StoredMap.update at h
      exact h
end Construction

section Iteration
variable {κ ν α β δ τ ε : Type}

/-- Consuming and borrowing the immutable entry list give the same snapshot. -/
def into_try_iter (entries : Entries κ ν) : Result ε (TryIter κ ν) := try_iter entries

def TryIter.len (it : TryIter κ ν) : Nat := it.endExclusive - it.begin

def TryIter.size_hint (it : TryIter κ ν) : Nat × Option Nat := (it.len, some it.len)

def TryIter.Valid (it : TryIter κ ν) : Prop :=
  it.begin ≤ it.endExclusive ∧ it.endExclusive ≤ it.entries.length ∧ it.entries.length < 2^32

/-- Abstract sequence of unconsumed entries, for mixed front/back traversal. -/
def TryIter.remaining (it : TryIter κ ν) : Entries κ ν :=
  (it.entries.drop it.begin).take it.len

theorem try_iter_snapshot {entries : Entries κ ν} (fits : entries.length < 2^32) :
    ∃ it, (try_iter entries : Result ε _) = .ok it ∧ it.Valid ∧ it.remaining = entries := by
  refine ⟨_, try_iter_spec entries fits, ⟨Nat.zero_le _, Nat.le_refl _, fits⟩, ?_⟩
  simp [TryIter.remaining, TryIter.len]

theorem TryIter.size_hint_exact {it : TryIter κ ν} (h : it.Valid) :
    it.size_hint = (it.remaining.length, some it.remaining.length) := by
  have within : it.len ≤ (it.entries.drop it.begin).length := by
    rw [List.length_drop, TryIter.len]
    exact Nat.sub_le_sub_right h.2.1 _
  rw [size_hint, remaining, List.length_take_of_le within]

variable (dk : κ → Except δ α) (dv : ν → Except τ β)

/-- MapTryIter discards both concrete conversion error types. The second
conversion is performed only after the first succeeds. -/
def convertPair (p : κ × ν) : Except Unit (α × β) :=
  ((dk p.1).mapError (fun _ => ())).bind fun k =>
    ((dv p.2).mapError (fun _ => ())).map (k, ·)

theorem TryIter.front {it : TryIter κ ν} (h : it.Valid) (active : it.begin < it.endExclusive) :
    ∃ p tail, (it.next dk dv : Result ε _) = .ok (some (convertPair dk dv p), tail) ∧
      tail.Valid ∧ tail.entries = it.entries ∧ it.remaining = p :: tail.remaining ∧
      tail.len + 1 = it.len := by
  obtain ⟨_, bound, fits⟩ := h
  refine ⟨it.entries[it.begin]'(by omega), _, next_ordered dk dv it active bound,
    ⟨active, bound, fits⟩, rfl, ?_, ?_⟩
  · simp only [remaining, len]
    rw [List.drop_eq_getElem_cons (show it.begin < it.entries.length by omega),
      show it.endExclusive - it.begin = it.endExclusive - (it.begin + 1) + 1 by omega]
    rfl
  · simp only [len]; omega

theorem TryIter.back {it : TryIter κ ν} (h : it.Valid) (active : it.begin < it.endExclusive) :
    ∃ p tail, (it.next_back dk dv : Result ε _) = .ok (some (convertPair dk dv p), tail) ∧
      tail.Valid ∧ tail.entries = it.entries ∧ it.remaining = tail.remaining ++ [p] ∧
      tail.len + 1 = it.len := by
  obtain ⟨_, bound, fits⟩ := h
  refine ⟨it.entries[it.endExclusive - 1]'(by omega), _, next_back_ordered dk dv it active bound,
    ⟨by dsimp; omega, by dsimp; omega, fits⟩, rfl, ?_, ?_⟩
  · simp only [remaining, len]
    rw [show it.endExclusive - it.begin = it.endExclusive - 1 - it.begin + 1 by omega,
      List.take_succ_eq_append_getElem (by rw [List.length_drop]; omega),
      List.getElem_drop]
    simp only [Nat.add_sub_of_le (show it.begin ≤ it.endExclusive - 1 by omega)]
  · simp only [len]; omega

/-- SDK iter.rs unwraps each returned conversion at the consuming step. -/
structure Iter (κ ν : Type) where
  inner : TryIter κ ν

def into_iter (entries : Entries κ ν) : Result ε (Iter κ ν) :=
  (into_try_iter entries).map Iter.mk

def iter (entries : Entries κ ν) : Result ε (Iter κ ν) := into_iter entries

def Iter.len (it : Iter κ ν) : Nat := it.inner.len

def Iter.size_hint (it : Iter κ ν) : Nat × Option Nat := it.inner.size_hint

def Iter.unwrap (step : Result ε (Option (Except Unit (α × β)) × TryIter κ ν)) :
    Result ε (Option (α × β) × Iter κ ν) := do
  let (result, tail) ← step
  match result with
  | none => return (none, ⟨tail⟩)
  | some (.error _) => throw .conversionPanic
  | some (.ok pair) => return (some pair, ⟨tail⟩)

def Iter.next (it : Iter κ ν) : Result ε (Option (α × β) × Iter κ ν) :=
  unwrap (it.inner.next dk dv)

def Iter.next_back (it : Iter κ ν) : Result ε (Option (α × β) × Iter κ ν) :=
  unwrap (it.inner.next_back dk dv)

theorem Iter.exhausted (it : Iter κ ν) (done : it.inner.endExclusive ≤ it.inner.begin) :
    (it.next dk dv : Result ε _) = .ok (none, it) ∧
    (it.next_back dk dv : Result ε _) = .ok (none, it) := by
  rw [next, next_back, next_exhausted dk dv it.inner done, next_back_exhausted dk dv it.inner done]
  exact ⟨rfl, rfl⟩

theorem Iter.front {it : Iter κ ν} (h : it.inner.Valid)
    (active : it.inner.begin < it.inner.endExclusive) :
    ∃ p tail, it.inner.remaining = p :: tail.remaining ∧ tail.Valid ∧
      (it.next dk dv : Result ε _) =
        match convertPair dk dv p with
        | .ok pair => .ok (some pair, ⟨tail⟩)
        | .error _ => .error .conversionPanic := by
  obtain ⟨p, tail, step, valid, _, rest, _⟩ := TryIter.front (ε := ε) dk dv h active
  refine ⟨p, tail, rest, valid, ?_⟩
  rw [next, step]
  cases convertPair dk dv p <;> rfl

theorem Iter.back {it : Iter κ ν} (h : it.inner.Valid)
    (active : it.inner.begin < it.inner.endExclusive) :
    ∃ p tail, it.inner.remaining = tail.remaining ++ [p] ∧ tail.Valid ∧
      (it.next_back dk dv : Result ε _) =
        match convertPair dk dv p with
        | .ok pair => .ok (some pair, ⟨tail⟩)
        | .error _ => .error .conversionPanic := by
  obtain ⟨p, tail, step, valid, _, rest, _⟩ := TryIter.back (ε := ε) dk dv h active
  refine ⟨p, tail, rest, valid, ?_⟩
  rw [next_back, step]
  cases convertPair dk dv p <;> rfl
end Iteration

section Aggregation
variable {κ ν α β σ : Type} (key : ValCodec κ) (value : ValCodec α)
  (f : σ → κ × α → σ)

/-- Run a pure accumulator over an SDK iter() snapshot. Its exact length is
the iteration bound. A failed key or value conversion aborts the traversal. -/
def Iter.foldSteps (dk : ν → Except δ κ) (dv : β → Except τ α) :
    Nat → Iter ν β → σ → Result Empty σ
  | 0, _, x => .ok x
  | n + 1, it, x => do
    let (item, tail) ← it.next dk dv
    match item with
    | none => return x
    | some p => foldSteps dk dv n tail (f x p)

/-- Typed collection bridge for sums and other pure folds. Neither the order
of the accumulator nor the order of the stored entries is rearranged. -/
theorem Iter.foldSteps_typed (xs : List (κ × α)) (it : Iter RuntimeVal RuntimeVal) (x : σ)
    (valid : it.inner.Valid)
    (typed : it.inner.remaining = xs.map (fun p => (key.encode p.1, value.encode p.2))) :
    it.foldSteps f key.decode value.decode it.len x = .ok (xs.foldl f x) := by
  induction xs generalizing it x with
  | nil =>
    have h := congrArg Prod.fst (TryIter.size_hint_exact valid)
    change it.len = it.inner.remaining.length at h
    rw [typed] at h
    rw [h]; rfl
  | cons p xs ih =>
    have h := congrArg Prod.fst (TryIter.size_hint_exact valid)
    change it.inner.len = it.inner.remaining.length at h
    rw [typed, List.length_map, List.length_cons] at h
    have active : it.inner.begin < it.inner.endExclusive := by
      unfold TryIter.len at h
      omega
    obtain ⟨entry, tail, step, ht, _, rest, count⟩ :=
      TryIter.front (ε := Empty) key.decode value.decode valid active
    rw [typed, List.map_cons] at rest
    obtain ⟨head, body⟩ := List.cons.inj rest
    subst entry
    have decoded : convertPair key.decode value.decode (key.encode p.1, value.encode p.2) =
        .ok p := by
      simp only [convertPair, key.roundtrip, value.roundtrip]
      rfl
    rw [decoded] at step
    rw [Iter.len, ← count, foldSteps, Iter.next, step]
    exact ih ⟨tail⟩ (f x p) ht body.symm

def foldEntries (m : CollectionAbi.Entries) (x : σ) : Result Empty σ := do
  let it ← iter m
  it.foldSteps f key.decode value.decode it.len x

theorem foldEntries_typed (xs : List (κ × α)) (x : σ) (fits : xs.length < 2^32) :
    foldEntries key value f (xs.map (fun p => (key.encode p.1, value.encode p.2))) x =
      .ok (xs.foldl f x) := by
  obtain ⟨it, snapshot, valid, typed⟩ := try_iter_snapshot (ε := Empty)
    (entries := xs.map (fun p => (key.encode p.1, value.encode p.2))) (by simpa)
  rw [foldEntries, iter, into_iter, into_try_iter, snapshot]
  exact Iter.foldSteps_typed key value f xs ⟨it⟩ x valid typed

/-- After a successful canonical projection, a fold over the original raw
map using lazy SDK iteration agrees with the typed list fold. -/
theorem foldEntries_decoded {m : CollectionAbi.Entries} {xs : OrderedMap key α} (x : σ)
    (decoded : (ValCodec.sdkMap key value).decode (.map m) = .ok xs) :
    foldEntries key value f m x = .ok (xs.val.foldl f x) := by
  rw [← RuntimeVal.map.inj (OrderedMap.canonical key value decoded)]
  exact foldEntries_typed key value f xs.val x xs.property.1

end Aggregation

section Sums

/-- A mathematical projection of all entries. No bounded machine arithmetic
or conversion success is implied by a raw projection. -/
def sumBy (amount : ν → Int) (m : Entries κ ν) : Int :=
  (m.map fun p => amount p.2).sum

variable {cmp : KeyCompare κ ε} {before after : Entries κ ν} {key : κ} {value : ν}
  (amount : ν → Int)

private theorem sumBy_split (m : Entries κ ν) (i : Nat) :
    sumBy amount m = sumBy amount (m.take i) + sumBy amount (m.drop i) := by
  unfold sumBy
  rw [← List.sum_append, ← List.map_append, List.take_append_drop]

/-- The subtracted amount is determined by the map before this exact write.
It is zero only by convention for a missing key, and is read without a
typed conversion. This handles both cardinality cases of set. -/
theorem sumBy_set (updated : set cmp before key value = .ok after) :
    ∃ previous, get cmp (Except.ok (ε := Unit)) before key = .ok previous ∧
      sumBy amount after = sumBy amount before + (amount value - (previous.map amount).getD 0) := by
  have put := set_iff_put.mp updated
  cases h : MapModel.find cmp before key with
  | error _ => simp [MapModel.put, h, Bind.bind, Except.bind] at put
  | ok r =>
    cases r with
    | found i =>
      obtain ⟨bound, read⟩ := MapModel.get_found h
      refine ⟨some before[i].2, ?_, ?_⟩
      · rw [get, try_get_present _ _ _ _ _ read]; rfl
      · rw [sumBy_split amount before i, List.drop_eq_getElem_cons bound,
          (MapModel.put_replaces h put).2.1, List.set_eq_take_append_cons_drop, ite_eq_left bound]
        simp only [sumBy, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
          Option.map_some, Option.getD_some]
        omega
    | missing i =>
      refine ⟨none, get_missing _ _ _ _ (MapModel.has_missing h), ?_⟩
      rw [sumBy_split amount before i, (MapModel.put_inserts h put).2.1]
      simp only [sumBy, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        Option.map_none, Option.getD_none]
      omega

theorem sumBy_remove {flag : Option Unit}
    (removed : remove cmp before key = .ok (flag, after)) :
    ∃ previous, get cmp (Except.ok (ε := Unit)) before key = .ok previous ∧
      flag.isSome = previous.isSome ∧
      sumBy amount after = sumBy amount before - (previous.map amount).getD 0 := by
  cases h : MapModel.find cmp before key with
  | error err =>
    have fail : contains_key cmp before key = .error (.host err) := by
      rw [contains_key, MapModel.has, h]; rfl
    simp [remove, fail, Bind.bind, Except.bind] at removed
  | ok r =>
    cases r with
    | found i =>
      obtain ⟨bound, read⟩ := MapModel.get_found h
      have present : contains_key cmp before key = .ok true := by
        rw [contains_key, MapModel.has_found h]; rfl
      simp only [remove, present, Bind.bind, Except.bind, ↓reduceIte] at removed
      change Except.bind (Except.mapError Error.host (MapModel.del cmp before key)) _ = _ at removed
      cases del : MapModel.del cmp before key with
      | error _ => simp [del, Except.mapError, Except.bind] at removed
      | ok next =>
        rw [del] at removed
        change Except.ok (some (), next) = _ at removed
        cases removed
        refine ⟨some before[i].2, ?_, rfl, ?_⟩
        · rw [get, try_get_present _ _ _ _ _ read]; rfl
        · rw [sumBy_split amount before i, List.drop_eq_getElem_cons bound,
            (MapModel.del_removes h del).2.1, List.eraseIdx_eq_take_drop_succ]
          simp only [sumBy, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
            Option.map_some, Option.getD_some]
          omega
    | missing i =>
      rw [remove_missing _ _ _ (MapModel.has_missing h)] at removed
      cases removed
      exact ⟨none, get_missing _ _ _ _ (MapModel.has_missing h), rfl, (Int.sub_zero _).symm⟩

theorem sumBy_decoded {κ α : Type} (k : ValCodec κ) (v : ValCodec α) (measure : α → Int)
    {m : CollectionAbi.Entries} {xs : OrderedMap k α}
    (decoded : (ValCodec.sdkMap k v).decode (.map m) = .ok xs) :
    foldEntries k v (fun n p => n + measure p.2) m 0 = .ok (sumBy measure xs.val) := by
  rw [foldEntries_decoded k v _ _ decoded, sumBy, List.sum_eq_foldl, List.foldl_map]

/-- Bridge a raw aggregate to a typed one on canonical maps. The projection
may be arbitrary on malformed entries because none are present here. -/
theorem sumBy_projection {κ α : Type} (k : ValCodec κ) (v : ValCodec α)
    (raw : RuntimeVal → Int) (measure : α → Int)
    (agrees : ∀ a, raw (v.encode a) = measure a)
    {m : CollectionAbi.Entries} {xs : OrderedMap k α}
    (decoded : (ValCodec.sdkMap k v).decode (.map m) = .ok xs) :
    sumBy raw m = sumBy measure xs.val := by
  rw [← RuntimeVal.map.inj (OrderedMap.canonical k v decoded)]
  simp [OrderedMap.entries, sumBy, List.map_map, Function.comp_def, agrees]

end Sums

-- For two successful assignments to the same entry, the intermediate
-- amount cancels. The aggregate is measured against the initial lookup.
theorem sumBy_overwrite {m n t : CollectionAbi.Entries} {key a b : RuntimeVal} (p : RuntimeVal → Int)
    (first : Map.set StoredMap.cmp m key a = .ok n)
    (second : Map.set StoredMap.cmp n key b = .ok t) :
    ∃ old, Map.get StoredMap.cmp (Except.ok (ε := Unit)) m key = .ok old ∧
      Map.sumBy p t = Map.sumBy p m + (p b - (old.map p).getD 0) := by
  obtain ⟨old, initial, changed⟩ := Map.sumBy_set p first
  obtain ⟨prev, read, changed'⟩ := Map.sumBy_set p second
  rw [Map.get_after_set_same Map.runtimeComparisonLaws first rfl] at read
  cases read
  refine ⟨old, initial, ?_⟩
  simp only [Option.map_some, Option.getD_some] at changed'
  omega
end SorobanLean.SDK.Map
#assert_module_standard_axioms
