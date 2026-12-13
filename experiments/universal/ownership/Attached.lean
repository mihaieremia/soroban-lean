import Linked
import Observed

namespace SorobanUniversal.Sequence.Ownership
open Aeneas Aeneas.Std srbl_host30 ProductionFlow Metered LiveSchedule CallerFuel
open soroban_env_host.vm.fuel_refillable
open Joined Delivery Bridge
set_option linter.concreteInstances false

local instance : StoreProjection := DisabledMeter.projection
abbrev model : srbl_Body.CallerModel := ⟨C⟩
local instance : srbl_Body.CallerModel := model

variable {S D : Type} (src : FuelRefillable C) (base : Methods) (c : C)
    (cx : Convert S (Trap D))

def token (c : C) (s : World S) := put c s.rest.1.fuel

def Attached (c : C) (s : World S) : Prop :=
  s.rest.1.fuel = counter c ∧ s.rest.1.disabled = disabled c (1, 6)

def fields (r : Resources) := (r.fuel, r.disabled)
def view (s : World S) := fields s.rest.1

theorem same (s : World S) :
    (token c s).ctx.store.inner.store_idx = c.ctx.store.inner.store_idx ∧
    (token c s).ctx.store.inner.engine = c.ctx.store.inner.engine ∧
    (token c s).ctx.store.data = c.ctx.store.data ∧
    (token c s).instance = c.instance ∧ on (token c s) = on c ∧
    put (token c s) (counter c) = c := by exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem framed (s t : World S) (h : view t = view s) (a : Attached c s) :
    Attached c t := ⟨(congrArg Prod.fst h).trans a.1, (congrArg Prod.snd h).trans a.2⟩

def run (s : World S) (p : Phase) :=
  Runtime.execute src c (((access cx).load p s).budget) p

def status (s : World S) (p : Phase) := (outcome ((access cx).load p s) p).1

def next (s : World S) (p : Phase) := (Metered.step (access cx) p s).2

def KeepsError : Prop := ∀ p e s, view (cx p e s).2 = view s

include base in
theorem advance (s : World S) (p : Phase) (a : Attached c s) (keep : KeepsError cx) :
    run src c cx s p = .ok (status cx s p, token c (next cx s p)) ∧
    Attached (token c (next cx s p)) (next cx s p) := by
  let i := (access cx).load p s
  let out := outcome i p
  have move : view (next cx s p) = (out.2.1, s.rest.1.disabled) := by
    change view ((access cx).commit p out s).2 = _
    simp only [access]
    cases h : out.1 with
    | Ok => rfl
    | Err e => exact keep p e (post s out)
  refine ⟨?_, rfl, (congrArg Prod.snd move).trans a.2⟩
  have fuel : (next cx s p).rest.1.fuel = out.2.1 := congrArg Prod.fst move
  have proof := (Runtime.dispatch src base c (1, 6) (fun _ => DisabledMeter.projected)
    s.rest.1.heap s.rest.1.ptr p).1
  unfold run status token
  rw [fuel]
  dsimp only [out, i, access]
  rw [a.1, a.2]
  exact proof
end SorobanUniversal.Sequence.Ownership
#assert_module_standard_axioms
#emit_soroban_theorem_type SorobanUniversal.Sequence.Ownership.same
#emit_soroban_theorem_type SorobanUniversal.Sequence.Ownership.framed
#emit_soroban_theorem_type SorobanUniversal.Sequence.Ownership.advance
