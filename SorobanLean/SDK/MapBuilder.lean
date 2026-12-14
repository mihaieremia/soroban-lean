import SorobanLean.SDK.StoredMap

/-! A freshly allocated map populated by ordered SDK set calls. -/
namespace SorobanLean.SDK.StoredMap
open SorobanLean.Host
open CollectionAbi (Entries)

variable {κ α : Type} (schema : Schema κ α)

def populate (m : Entries) : List (κ × α) → Map.Result Empty Entries
  | [] => .ok m
  | (key, value) :: tail => do
    let next ← Map.set cmp m (schema.key.encode key) (schema.value.encode value)
    populate next tail

variable [DecidableEq κ]

def replaceAt (view : View κ α) (pair : κ × α) : View κ α :=
  fun q => if q = pair.1 then some pair.2 else view q

theorem populate_sound {m n : Entries} {v : View κ α} (pairs : List (κ × α))
    (rep : Represents schema m v) (ok : populate schema m pairs = .ok n) :
    Represents schema n (pairs.foldl replaceAt v) := by
  induction pairs generalizing m v with
  | nil => cases ok; exact rep
  | cons pair tail ih =>
    obtain ⟨k,x⟩ := pair
    cases step : Map.set cmp m (schema.key.encode k) (schema.value.encode x) with
    | error e => simp [populate, step, Bind.bind, Except.bind] at ok
    | ok next =>
      simp only [populate, step, Bind.bind, Except.bind] at ok
      apply ih _ ok
      apply modify_sound schema ⟨k, fun _ => some x⟩ rep
      simp only [modify, rep.2, Bind.bind, Except.bind, write, step]

end SorobanLean.SDK.StoredMap
#assert_module_standard_axioms
