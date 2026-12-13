import SorobanLeanAeneas.SdkModels
import SorobanLean.ProofAudit

/-! Drop-in bindings for pure Aeneas projects using the collection shim.
Import this module in TypesExternal and FunsExternal. Its namespace matches
generated calls, so it is intentionally excluded from the umbrella library.
The model assumes decodable elements, valid handles in one environment,
representable intermediate lengths and sufficient resources. Input map lists
must be in host key order without duplicates. There is no map insertion model
here because an arbitrary Lean key type does not determine host ordering.
Unchecked accesses trap on absent elements. -/

open Aeneas Aeneas.Std Result
open SorobanLeanAeneas

namespace soroban_sdk_aeneas_shim

abbrev Env := Unit
abbrev Vec (T : Type) := List T
abbrev Bytes := SdkModels.Bytes.T
abbrev BytesN := SdkModels.BytesN.T
abbrev Map (K V : Type) := List (K × V)

private def unwrapElt {T : Type} : Option T → Result T
  | none => fail .panic
  | some x => ok x

namespace Vec
variable {T : Type}

def new (T : Type) (env : Env) := SdkModels.Vec.new T env
def from_array {N : Std.Usize} (_ : Env) (a : Std.Array T N) : Result (Vec T) := ok a.val
def from_slice (_ : Env) (s : Slice T) : Result (Vec T) := ok s.val
def len (v : Vec T) := SdkModels.Vec.len v
def is_empty (v : Vec T) := SdkModels.Vec.is_empty v
def get (v : Vec T) := SdkModels.Vec.get v
def get_unchecked (v : Vec T) (i : Std.U32) := unwrapElt v[i.val]?
def set (v : Vec T) := SdkModels.Vec.set v
def first (v : Vec T) : Result (Option T) := ok v.head?
def first_unchecked (v : Vec T) := unwrapElt v.head?
def last (v : Vec T) : Result (Option T) := ok v.getLast?
def last_unchecked (v : Vec T) := unwrapElt v.getLast?
def remove (v : Vec T) := SdkModels.Vec.remove v
def remove_unchecked (v : Vec T) (i : Std.U32) : Result (Vec T) :=
  if i.val < v.length then ok (v.eraseIdx i.val) else fail .panic

def push_front (v : Vec T) (x : T) : Result (Vec T) := ok (x :: v)
def push_back (v : Vec T) := SdkModels.Vec.push_back v
def pop_front (v : Vec T) : Result (Option T × Vec T) := ok (v.head?, v.tail)
def pop_back (v : Vec T) : Result (Option T × Vec T) := ok (v.getLast?, v.dropLast)
def pop_front_unchecked (v : Vec T) : Result (T × Vec T) := do
  let x ← first_unchecked v
  ok (x, v.tail)
def pop_back_unchecked (v : Vec T) : Result (T × Vec T) := do
  let x ← last_unchecked v
  ok (x, v.dropLast)

def insert (v : Vec T) (i : Std.U32) (x : T) : Result (Vec T) :=
  if i.val ≤ v.length then ok (v.take i.val ++ x :: v.drop i.val) else fail .panic

def append (v : Vec T) := SdkModels.Vec.append v
def extend_from_array {N : Std.Usize} (v : Vec T) (a : Std.Array T N) := append v a.val
def extend_from_slice (v : Vec T) (s : Slice T) := append v s.val

theorem pop_front_push_front (v : Vec T) (x : T) :
    (do let w ← push_front v x; pop_front w) = ok (some x, v) := by
  simp [push_front, pop_front]

theorem pop_back_push_back (v : Vec T) (x : T) :
    (do let w ← push_back v x; pop_back w) = ok (some x, v) := by
  simp [push_back, SdkModels.Vec.push_back, pop_back]

theorem last_unchecked_append (v : Vec T) (x : T) :
    last_unchecked (v ++ [x]) = ok x := by
  simp [last_unchecked, unwrapElt]

theorem get_unchecked_oob (v : Vec T) (i : Std.U32) (h : v.length ≤ i.val) :
    get_unchecked v i = fail .panic := by
  simp [get_unchecked, List.getElem?_eq_none h, unwrapElt]
end Vec

namespace Bytes
def new (env : Env) := SdkModels.Bytes.new env
def from_array {N : Std.Usize} (env : Env) (a : Std.Array Std.U8 N) := Vec.from_array env a
def from_slice (env : Env) := SdkModels.Bytes.from_slice env
def len (b : Bytes) := Vec.len b
def is_empty (b : Bytes) := Vec.is_empty b
def get (b : Bytes) := Vec.get b
def get_unchecked (b : Bytes) := Vec.get_unchecked b
def set (b : Bytes) := Vec.set b
def first (b : Bytes) := Vec.first b
def first_unchecked (b : Bytes) := Vec.first_unchecked b
def last (b : Bytes) := Vec.last b
def last_unchecked (b : Bytes) := Vec.last_unchecked b
def remove (b : Bytes) := Vec.remove b
def remove_unchecked (b : Bytes) := Vec.remove_unchecked b
def push_back (b : Bytes) := Vec.push_back b
def pop_back (b : Bytes) := Vec.pop_back b
def pop_back_unchecked (b : Bytes) := Vec.pop_back_unchecked b
def insert (b : Bytes) := Vec.insert b
def insert_from_bytes (b : Bytes) (i : Std.U32) (xs : Bytes) : Result Bytes :=
  if i.val ≤ b.length then ok (b.take i.val ++ xs ++ b.drop i.val) else fail .panic
def insert_from_array {N : Std.Usize} (b : Bytes) (i : Std.U32) (a : Std.Array Std.U8 N) :=
  insert_from_bytes b i a.val
def insert_from_slice (b : Bytes) (i : Std.U32) (s : Slice Std.U8) := insert_from_bytes b i s.val
def append (b : Bytes) := Vec.append b
def extend_from_array {N : Std.Usize} (b : Bytes) (a : Std.Array Std.U8 N) :=
  Vec.extend_from_array b a
def extend_from_slice (b : Bytes) := Vec.extend_from_slice b
end Bytes

namespace BytesN
variable {N : Std.Usize}
def from_array (env : Env) (a : Std.Array Std.U8 N) := SdkModels.BytesN.from_array env a
def to_array (b : BytesN N) := SdkModels.BytesN.to_array b
def to_bytes (b : BytesN N) : Result Bytes := ok b.val
def as_bytes (b : BytesN N) := to_bytes b
def into_bytes (b : BytesN N) := to_bytes b
def len (b : BytesN N) := Bytes.len b.val
def is_empty (b : BytesN N) := Bytes.is_empty b.val
def get (b : BytesN N) := Bytes.get b.val
def get_unchecked (b : BytesN N) := Bytes.get_unchecked b.val
def first (b : BytesN N) := Bytes.first b.val
def first_unchecked (b : BytesN N) := Bytes.first_unchecked b.val
def last (b : BytesN N) := Bytes.last b.val
def last_unchecked (b : BytesN N) := Bytes.last_unchecked b.val
end BytesN

namespace Map
variable {K V : Type}
def new (K V : Type) (env : Env) := SdkModels.Map.new K V env
def len (m : Map K V) := SdkModels.Map.len m
def is_empty (m : Map K V) := SdkModels.Map.is_empty m
def keys (m : Map K V) := SdkModels.Map.keys m
def values (m : Map K V) : Result (Vec V) := ok (m.map Prod.snd)
end Map

end soroban_sdk_aeneas_shim

#assert_module_standard_axioms
