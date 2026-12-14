import Aeneas
import SorobanLeanAeneas.ResultLemmas

/-! # Draft-to-extraction bridge

A keyed-member draft states `post.m = pre.m + Σ ± delta` about a straight-line model that
SRBL builds from the source. The bridge states the same fact about the Aeneas extraction of the
endpoint. The extracted closure is copied with its entry read and entry write as parameters
`read` and `write`. The obligation is

    root read write args = ok r →
      root read (guard P write) args = ok r

where `guard P write` panics unless the written entry satisfies `P`. A guarded write that leaves
a successful call unchanged means that every write on that call satisfies `P`, for every `write`.

This file holds the lemmas and tactics that discharge such obligations: `guard`, the delta facts
of `Option::unwrap`, `lift` and checked integer addition and subtraction, and `draft_bridge`,
which walks the shared prefix of the two calls and closes the guarded write. -/

namespace SorobanLeanAeneas.DraftBridge

open Aeneas Aeneas.Std Result

/-- The write `w`, guarded by `P` on the written value. -/
def guard {S K V : Type _} (P : V → Prop) [DecidablePred P] (w : S → K → V → Result Unit) :
    S → K → V → Result Unit :=
  fun s k v => if P v then w s k v else fail .panic

theorem guard_of {S K V : Type _} {P : V → Prop} [DecidablePred P] {w : S → K → V → Result Unit}
    {s : S} {k : K} {v : V} (hp : P v) : guard P w s k v = w s k v := by
  simp [guard, hp]

theorem unwrap_eq_ok {α : Type _} {o : Option α} {y : α}
    (h : core.option.Option.unwrap o = ok y) : o = some y := by
  cases o <;> simp_all [core.option.Option.unwrap]

theorem lift_eq_ok {α : Type _} {x y : α} (h : lift x = ok y) : x = y := by
  simpa [lift] using h

theorem checked_add_val {ty} {a b z : IScalar ty}
    (h : core.num.checked_add_IScalar a b = some z) : z.val = a.val + b.val := by
  have s := core.num.checked_add_IScalar_bv_spec a b; rw [h] at s; exact s.2.2.1

theorem checked_sub_val {ty} {a b z : IScalar ty}
    (h : core.num.checked_sub_IScalar a b = some z) : z.val = a.val - b.val := by
  have s := core.num.checked_sub_IScalar_bv_spec a b; rw [h] at s; exact s.2.2.1

theorem checked_add_uval {ty} {a b z : UScalar ty}
    (h : core.num.checked_add_UScalar a b = some z) : z.val = a.val + b.val := by
  have s := core.num.checked_add_UScalar_bv_spec a b; rw [h] at s; exact s.2.1

theorem checked_sub_uval {ty} {a b z : UScalar ty}
    (h : core.num.checked_sub_UScalar a b = some z) : z.val = a.val - b.val := by
  have s := core.num.checked_sub_UScalar_bv_spec a b; rw [h] at s; exact s.2.1

end SorobanLeanAeneas.DraftBridge

set_option hygiene false in
/-- Walk the shared prefix of `h : f write = ok r` and the goal `f (guard P write) = ok r`,
then derive the delta facts and close the guarded write. -/
macro "draft_bridge" : tactic => `(tactic| (
  repeat (first
    | (obtain ⟨_, hx, h⟩ := SorobanLeanAeneas.ResultLemmas.bind_eq_ok h
       simp only [hx, Aeneas.Std.bind_ok] at h ⊢))
  repeat (first
    | (have := SorobanLeanAeneas.DraftBridge.unwrap_eq_ok ‹core.option.Option.unwrap _ = ok _›
       clear ‹core.option.Option.unwrap _ = ok _›)
    | (have := SorobanLeanAeneas.DraftBridge.lift_eq_ok ‹lift _ = ok _›
       clear ‹lift _ = ok _›))
  try simp_all only [Option.some.injEq]
  try subst_vars
  rw [SorobanLeanAeneas.DraftBridge.guard_of] <;> first
    | exact h
    | (first
        | have := SorobanLeanAeneas.DraftBridge.checked_add_val (by assumption)
        | have := SorobanLeanAeneas.DraftBridge.checked_sub_val (by assumption)
        | have := SorobanLeanAeneas.DraftBridge.checked_add_uval (by assumption)
        | have := SorobanLeanAeneas.DraftBridge.checked_sub_uval (by assumption)
        | skip)
      simp only at *
      omega))
