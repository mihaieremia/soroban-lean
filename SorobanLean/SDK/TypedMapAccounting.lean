import SorobanLean.SDK.SupplyLedger
import SorobanLean.SDK.MapAccounting
import SorobanLean.SDK.CollectionProjection

namespace SorobanLean.SDK.StoredMap
open SorobanLean.Host StorageCodecs
open CollectionAbi (Entries)

variable {κ α : Type} (key : ValCodec κ) (value : ValCodec α)

theorem set_canonical (xs : OrderedMap key α) (k : κ) (x : α) {n : Entries}
    (ok : Map.set cmp (OrderedMap.entries key value xs) (key.encode k) (value.encode x) = .ok n) :
    ∃ ys : OrderedMap key α, n = OrderedMap.entries key value ys := by
  have put := Map.set_iff_put.mp ok
  have bound := (MapModel.put_preserves_order put).1
  have order := Map.set_ordered Map.runtimeComparisonLaws ok
  have split : ∃ i j, n = (OrderedMap.entries key value xs).take i ++
      (key.encode k, value.encode x) :: (OrderedMap.entries key value xs).drop j := by
    cases step : MapModel.find cmp (OrderedMap.entries key value xs) (key.encode k) with
    | error => simp [MapModel.put, step, Bind.bind, Except.bind] at put
    | ok choice =>
      cases choice <;> simp only [MapModel.put, step, Bind.bind, Except.bind] at put <;>
        exact ⟨_, _, ((MapModel.from_sorted_spec _ _ _).mp put).2.2⟩
  obtain ⟨i, j, eq⟩ := split
  let ys := xs.val.take i ++ (k, x) :: xs.val.drop j
  have enc : n = ys.map (fun p => (key.encode p.1, value.encode p.2)) := by
    simp [eq, ys, OrderedMap.entries, List.map_take, List.map_drop]
  rw [enc, List.length_map] at bound
  rw [enc, List.pairwise_map] at order
  exact ⟨⟨ys, bound, order.imp (fun lt => Except.ok.inj lt)⟩, enc⟩

theorem populate_canonical (xs : OrderedMap key α) (pairs : List (κ × α)) {n : Entries}
    (ok : populate (OrderedMap.schema key value) (OrderedMap.entries key value xs) pairs = .ok n) :
    ∃ ys : OrderedMap key α, n = OrderedMap.entries key value ys := by
  induction pairs generalizing xs with
  | nil => cases ok; exact ⟨xs, rfl⟩
  | cons p tail ih =>
    obtain ⟨k, x⟩ := p
    change (Map.set cmp (OrderedMap.entries key value xs) (key.encode k) (value.encode x) >>=
      fun next => populate (OrderedMap.schema key value) next tail) = .ok n at ok
    cases step : Map.set cmp (OrderedMap.entries key value xs) (key.encode k) (value.encode x) with
    | error => simp [step, Bind.bind, Except.bind] at ok
    | ok next =>
      obtain ⟨ys, rfl⟩ := set_canonical key value xs k x step
      simp only [step, Bind.bind, Except.bind] at ok
      exact ih ys ok

variable [DecidableEq κ]

def fieldChange (amount : α → Int) (xs : OrderedMap key α) (pairs : List (κ × α)) :=
  let raw := SupplyLedger.rawAmount ⟨key, value, amount⟩
  let schema := OrderedMap.schema key value
  netChange schema raw (amounts schema raw (OrderedMap.entries key value xs)) pairs

theorem field_sum (amount : α → Int) (xs : OrderedMap key α) (pairs : List (κ × α)) {n : Entries}
    (ok : populate (OrderedMap.schema key value) (OrderedMap.entries key value xs) pairs = .ok n) :
    ∃ (ys : OrderedMap key α) (delta : Int), n = OrderedMap.entries key value ys ∧
      fieldChange key value amount xs pairs = .ok delta ∧
      Map.sumBy amount ys.val = Map.sumBy amount xs.val + delta := by
  obtain ⟨ys, rfl⟩ := populate_canonical key value xs pairs ok
  let book : SupplyLedger.Schema κ α := ⟨key, value, amount⟩
  obtain ⟨delta, calcDelta, total⟩ := populate_sum (OrderedMap.schema key value)
    (SupplyLedger.rawAmount book) pairs (OrderedMap.ordered key value xs) ok
  refine ⟨ys, delta, rfl, calcDelta, ?_⟩
  exact (SupplyLedger.sum_raw book ys).symm.trans
    (total.trans (congrArg (· + delta) (SupplyLedger.sum_raw book xs)))

end SorobanLean.SDK.StoredMap
#assert_module_standard_axioms
