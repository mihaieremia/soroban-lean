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
integer arithmetic, plus `draft_bridge`, which walks the shared prefix of the two calls
(including `if`/`then`/`else` branches under path guards) and closes the guarded write. -/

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

section Tactics

open Lean Elab Tactic Meta Aeneas.Std

private def unpackByHead (heads : List (Name × Name)) : TacticM Unit := do
  let mut added := true
  while added do
    added := false
    let found ← withMainContext do
      let lctx ← getLCtx
      for ldecl in lctx do
        if ldecl.isImplementationDetail then continue
        let some (_, lhs, _) := ldecl.type.eq? | continue
        let some fn := lhs.getAppFn.constName? | continue
        for (headName, lemmaName) in heads do
          if fn == headName then
            try
              let pf ← mkAppM lemmaName #[mkFVar ldecl.fvarId]
              let mvarId ← getMainGoal
              let (_, mvarId') ← mvarId.note `h_db pf
              let mvarId'' ← mvarId'.clear ldecl.fvarId
              replaceMainGoal [mvarId'']
              return true
            catch _ => pure ()
      return false
    added := found

elab "draft_bridge_unpack_wraps" : tactic =>
  unpackByHead [
    (``Aeneas.Std.core.option.Option.unwrap, ``SorobanLeanAeneas.DraftBridge.unwrap_eq_ok),
    (``Aeneas.Std.lift, ``SorobanLeanAeneas.DraftBridge.lift_eq_ok),
    (``Aeneas.Std.massert, ``SorobanLeanAeneas.ResultLemmas.massert_eq_ok)
  ]

elab "draft_bridge_unpack_arith" : tactic =>
  unpackByHead [
    (``Aeneas.Std.core.num.checked_add_IScalar, ``SorobanLeanAeneas.DraftBridge.checked_add_val),
    (``Aeneas.Std.core.num.checked_sub_IScalar, ``SorobanLeanAeneas.DraftBridge.checked_sub_val),
    (``Aeneas.Std.I128.checked_add, ``SorobanLeanAeneas.DraftBridge.checked_add_i128_val),
    (``Aeneas.Std.I128.checked_sub, ``SorobanLeanAeneas.DraftBridge.checked_sub_i128_val),
    (``Aeneas.Std.core.num.checked_add_UScalar, ``SorobanLeanAeneas.DraftBridge.checked_add_uval),
    (``Aeneas.Std.core.num.checked_sub_UScalar, ``SorobanLeanAeneas.DraftBridge.checked_sub_uval)
  ]

end Tactics

set_option hygiene false in
macro "draft_bridge_step" : tactic => `(tactic| (
  repeat (
    obtain ⟨_, hx, h⟩ := SorobanLeanAeneas.ResultLemmas.bind_eq_ok h
    simp only [hx, Aeneas.Std.bind_ok] at h ⊢)))

set_option hygiene false in
/-- Walk the shared prefix of `h : f write = ok r` and the goal `f (guard P write) = ok r`,
handling path guards (`ite`), intermediate binds, and tail writes, then derive the delta facts
and close the guarded write. -/
macro "draft_bridge" : tactic => `(tactic| (
  draft_bridge_step
  try (
    simp only [*, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true] at h ⊢
    draft_bridge_step)
  draft_bridge_unpack_wraps
  try simp_all only [Option.some.injEq, Aeneas.Std.Result.ok.injEq]
  try subst_vars
  draft_bridge_unpack_arith
  first
    | exact h
    | (rw [SorobanLeanAeneas.DraftBridge.guard_of] <;> first
        | exact h
        | (simp only at *; try omega))
    | (rw [SorobanLeanAeneas.DraftBridge.key_guard_of] <;> first
        | exact h
        | (simp only at *; try omega))))
