import SorobanLean.SDK.StorageCodecs
import SorobanLean.Host.CollectionAbi

/-! Eager, canonical typed projections of admitted SDK collection objects.
The SDK's own map wrapper checks the outer object only. Projecting the whole
map here additionally checks *every* member, canonical re-encoding, strict
host key order and the u32 length bound. A rejected projection says nothing
about whether a particular lazy SDK lookup would succeed. This layer has no
guest handles, host allocation, budget, or ledger admission. -/
namespace SorobanLean.SDK.StorageCodecs
open SorobanLean.Host

variable {κ α : Type} (key : ValCodec κ) (value : ValCodec α)

def OrderedMap.Valid (xs : List (κ × α)) : Prop :=
  xs.length < 2^32 ∧ xs.Pairwise (fun a b =>
    ValueOrder.compareValues (key.encode a.1) (key.encode b.1) = .lt)

instance (xs : List (κ × α)) : Decidable (OrderedMap.Valid key xs) := by
  unfold OrderedMap.Valid
  infer_instance

abbrev OrderedMap (key : ValCodec κ) (α : Type) :=
  {xs : List (κ × α) // OrderedMap.Valid key xs}

namespace OrderedMap

def entries (xs : OrderedMap key α) : CollectionAbi.Entries :=
  xs.val.map (fun p => (key.encode p.1, value.encode p.2))

theorem ordered (xs : OrderedMap key α) : CollectionAbi.Ordered (entries key value xs) := by
  unfold CollectionAbi.Ordered entries
  rw [List.pairwise_map]
  exact xs.property.2.imp (fun lt => congrArg (Except.ok (ε := Empty)) lt)

theorem fits (xs : OrderedMap key α) : (entries key value xs).length < 2^32 := by
  simpa only [entries, List.length_map] using xs.property.1

def read : CollectionAbi.Entries → Except HostError (List (κ × α))
  | [] => .ok []
  | (k, v) :: rest => do
    let a ← key.decode k
    let b ← value.decode v
    let more ← read rest
    return (a, b) :: more

theorem read_encode (xs : List (κ × α)) :
    read key value (xs.map (fun p => (key.encode p.1, value.encode p.2))) = .ok xs := by
  induction xs with
  | nil => rfl
  | cons p tail ih =>
    simp [read, key.roundtrip, value.roundtrip, ih, Bind.bind, Except.bind, Pure.pure, Except.pure]

def check (raw : CollectionAbi.Entries) (xs : List (κ × α)) :
    Except HostError (OrderedMap key α) :=
  if h : Valid key xs then
    if entries key value ⟨xs, h⟩ = raw then .ok ⟨xs, h⟩ else .error HostError.unexpectedType
  else .error HostError.unexpectedType

def decode : RuntimeVal → Except HostError (OrderedMap key α)
  | .map raw => (read key value raw).bind (check key value raw)
  | _ => .error HostError.unexpectedType

theorem roundtrip (xs : OrderedMap key α) :
    decode key value (.map (entries key value xs)) = .ok xs := by
  simp only [decode, entries]
  rw [read_encode]
  simp [Except.bind, check, xs.property, entries]

theorem canonical {raw : RuntimeVal} {xs : OrderedMap key α}
    (h : decode key value raw = .ok xs) : RuntimeVal.map (entries key value xs) = raw := by
  cases raw <;> simp only [decode, reduceCtorEq] at h
  rename_i pairs
  cases parsed : read key value pairs with
  | error err => simp [parsed, Except.bind] at h
  | ok ys =>
    simp only [parsed, Except.bind, check] at h
    split at h
    · split at h
      · cases h; exact congrArg RuntimeVal.map (by assumption)
      · contradiction
    · contradiction

end OrderedMap

def ValCodec.sdkMap : ValCodec (OrderedMap key α) :=
  mkOfRoundtrip (fun xs => .map (OrderedMap.entries key value xs))
    (OrderedMap.decode key value) (OrderedMap.roundtrip key value)

theorem ValCodec.sdkMap_exact {raw : RuntimeVal} {xs : OrderedMap key α} :
    (sdkMap key value).decode raw = .ok xs ↔ (sdkMap key value).encode xs = raw := by
  constructor
  · exact OrderedMap.canonical key value
  · rintro rfl
    exact (sdkMap key value).roundtrip xs

end SorobanLean.SDK.StorageCodecs
#assert_module_standard_axioms
