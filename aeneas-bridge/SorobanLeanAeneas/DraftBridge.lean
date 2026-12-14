import Aeneas
import SorobanLeanAeneas.ResultLemmas

/-! # Draft-to-extraction bridge

A keyed-member or storage-frame claim over an Aeneas-extracted function parameterizes the
extracted closure over its storage `read` and `write` operations:

    root read write args = ok r →
      root read (guard P write) args = ok r

where `guard P write` panics unless the written value satisfies `P`, and `key_guard P write`
panics unless the written key satisfies `P`. A guarded write that leaves a successful call
unchanged means that every write on that call satisfies `P`, for every `write`.

This file holds the lemmas and tactics that discharge such obligations: `guard`, `key_guard`,
the delta facts of `Option::unwrap`, `Option::unwrap_or_else`, `massert`, `lift`, and checked
or unchecked integer arithmetic, plus `draft_bridge`, which walks the shared prefix of the two
calls (including `if`/`then`/`else` branches under path guards) and closes the guarded write. -/

namespace SorobanLeanAeneas.DraftBridge

open Aeneas Aeneas.Std Result

/-- The write `w`, guarded by `P` on the written value. -/
def guard {S K V : Type _} (P : V → Prop) [DecidablePred P] (w : S → K → V → Result Unit) :
    S → K → V → Result Unit :=
  fun s k v => if P v then w s k v else fail .panic

theorem guard_of {S K V : Type _} {P : V → Prop} [DecidablePred P] {w : S → K → V → Result Unit}
    {s : S} {k : K} {v : V} (hp : P v) : guard P w s k v = w s k v := by
  simp [guard, hp]

/-- The write `w`, guarded by `P` on the written key. -/
def key_guard {S K V : Type _} (P : K → Prop) [DecidablePred P] (w : S → K → V → Result Unit) :
    S → K → V → Result Unit :=
  fun s k v => if P k then w s k v else fail .panic

theorem key_guard_of {S K V : Type _} {P : K → Prop} [DecidablePred P]
    {w : S → K → V → Result Unit} {s : S} {k : K} {v : V} (hp : P k) :
    key_guard P w s k v = w s k v := by
  simp [key_guard, hp]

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

theorem checked_add_i128_val {a b z : Std.I128}
    (h : I128.checked_add a b = some z) : z.val = a.val + b.val :=
  checked_add_val (show core.num.checked_add_IScalar a b = some z from h)

theorem checked_sub_i128_val {a b z : Std.I128}
    (h : I128.checked_sub a b = some z) : z.val = a.val - b.val :=
  checked_sub_val (show core.num.checked_sub_IScalar a b = some z from h)

theorem checked_add_uval {ty} {a b z : UScalar ty}
    (h : core.num.checked_add_UScalar a b = some z) : z.val = a.val + b.val := by
  have s := core.num.checked_add_UScalar_bv_spec a b; rw [h] at s; exact s.2.1

theorem checked_sub_uval {ty} {a b z : UScalar ty}
    (h : core.num.checked_sub_UScalar a b = some z) : z.val = a.val - b.val := by
  have s := core.num.checked_sub_UScalar_bv_spec a b; rw [h] at s; exact s.2.1

end SorobanLeanAeneas.DraftBridge

set_option hygiene false in
/-- Unpack `Option.unwrap`, `lift`, `massert`, and `I128`/`IScalar`/`UScalar` arithmetic
hypotheses in the local context. -/
macro "draft_bridge_unpack" : tactic => `(tactic| (
  repeat (first
    | (have := SorobanLeanAeneas.DraftBridge.unwrap_eq_ok ‹core.option.Option.unwrap _ = ok _›
       clear ‹core.option.Option.unwrap _ = ok _›)
    | (have := SorobanLeanAeneas.DraftBridge.lift_eq_ok ‹lift _ = ok _›
       clear ‹lift _ = ok _›)
    | (have := SorobanLeanAeneas.ResultLemmas.massert_eq_ok ‹massert _ = ok ()›
       clear ‹massert _ = ok ()›))
  try simp_all only [Option.some.injEq]
  try subst_vars
  repeat (first
    | (have := SorobanLeanAeneas.DraftBridge.checked_add_val ‹core.num.checked_add_IScalar _ _ = some _›
       clear ‹core.num.checked_add_IScalar _ _ = some _›)
    | (have := SorobanLeanAeneas.DraftBridge.checked_sub_val ‹core.num.checked_sub_IScalar _ _ = some _›
       clear ‹core.num.checked_sub_IScalar _ _ = some _›)
    | (have := SorobanLeanAeneas.DraftBridge.checked_add_i128_val ‹I128.checked_add _ _ = some _›
       clear ‹I128.checked_add _ _ = some _›)
    | (have := SorobanLeanAeneas.DraftBridge.checked_sub_i128_val ‹I128.checked_sub _ _ = some _›
       clear ‹I128.checked_sub _ _ = some _›)
    | (have := SorobanLeanAeneas.DraftBridge.checked_add_uval ‹core.num.checked_add_UScalar _ _ = some _›
       clear ‹core.num.checked_add_UScalar _ _ = some _›)
    | (have := SorobanLeanAeneas.DraftBridge.checked_sub_uval ‹core.num.checked_sub_UScalar _ _ = some _›
       clear ‹core.num.checked_sub_UScalar _ _ = some _›)
    | (have := SorobanLeanAeneas.ResultLemmas.i128_add_eq_ok ‹(_ + _ : Result Std.I128) = ok _›
       clear ‹(_ + _ : Result Std.I128) = ok _›)
    | (have := SorobanLeanAeneas.ResultLemmas.i128_sub_eq_ok ‹(_ - _ : Result Std.I128) = ok _›
       clear ‹(_ - _ : Result Std.I128) = ok _›))))

set_option hygiene false in
/-- Walk the shared prefix of `h : f write = ok r` and the goal `f (guard P write) = ok r`,
handling path guards (`ite`), intermediate binds, and tail writes, then derive the delta facts
and close the guarded write. -/
macro "draft_bridge" : tactic => `(tactic| (
  try simp only [*, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true] at h ⊢
  repeat (first
    | (obtain ⟨_, hx, h⟩ := SorobanLeanAeneas.ResultLemmas.bind_eq_ok h
       simp only [hx, Aeneas.Std.bind_ok] at h ⊢)
    | (try simp only [*, ↓reduceIte] at h ⊢
       obtain ⟨_, hx, h⟩ := SorobanLeanAeneas.ResultLemmas.bind_eq_ok h
       simp only [hx, Aeneas.Std.bind_ok] at h ⊢))
  draft_bridge_unpack
  first
    | exact h
    | (rw [SorobanLeanAeneas.DraftBridge.guard_of] <;> first
        | exact h
        | (simp only at *; try omega))
    | (rw [SorobanLeanAeneas.DraftBridge.key_guard_of] <;> first
        | exact h
        | (simp only at *; try omega))))
