import Aeneas
import SorobanLean.ProofAudit
import SorobanLeanAeneas.ResultLemmas
import SorobanLeanAeneas.SdkModels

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

theorem checked_mul_val {ty} {a b z : IScalar ty}
    (h : core.num.checked_mul_IScalar a b = some z) : z.val = a.val * b.val := by
  have s := core.num.checked_mul_IScalar_bv_spec a b; rw [h] at s; exact s.2.2.1

theorem checked_div_val {ty} {a b z : IScalar ty}
    (h : core.num.checked_div_IScalar a b = some z) : z.val = Int.tdiv a.val b.val := by
  have s := core.num.checked_div_IScalar_bv_spec a b; rw [h] at s; exact s.2.2.1

theorem checked_div_ne_zero {ty} {a b z : IScalar ty}
    (h : core.num.checked_div_IScalar a b = some z) : b.val ≠ 0 := by
  have s := core.num.checked_div_IScalar_bv_spec a b; rw [h] at s; exact s.1

theorem checked_div_of_nonneg_pos_val {ty} {a b z : IScalar ty}
    (ha : 0 ≤ a.val) (_hb : 0 < b.val)
    (h : core.num.checked_div_IScalar a b = some z) : z.val = a.val / b.val := by
  rw [checked_div_val h, Int.tdiv_eq_ediv_of_nonneg ha]

theorem checked_mul_uval {ty} {a b z : UScalar ty}
    (h : core.num.checked_mul_UScalar a b = some z) : z.val = a.val * b.val := by
  have s := core.num.checked_mul_UScalar_bv_spec a b; rw [h] at s; exact s.2.1

theorem checked_div_uval {ty} {a b z : UScalar ty}
    (h : core.num.checked_div_UScalar a b = some z) : z.val = a.val / b.val := by
  have s := core.num.checked_div_UScalar_bv_spec a b; rw [h] at s; exact s.2.1

theorem checked_div_uval_ne_zero {ty} {a b z : UScalar ty}
    (h : core.num.checked_div_UScalar a b = some z) : b.val ≠ 0 := by
  have s := core.num.checked_div_UScalar_bv_spec a b; rw [h] at s; exact s.1

theorem checked_add_i32_val {a b z : Std.I32}
    (h : I32.checked_add a b = some z) : z.val = a.val + b.val :=
  checked_add_val (show core.num.checked_add_IScalar a b = some z from h)

theorem checked_sub_i32_val {a b z : Std.I32}
    (h : I32.checked_sub a b = some z) : z.val = a.val - b.val :=
  checked_sub_val (show core.num.checked_sub_IScalar a b = some z from h)

theorem checked_mul_i32_val {a b z : Std.I32}
    (h : I32.checked_mul a b = some z) : z.val = a.val * b.val :=
  checked_mul_val (show core.num.checked_mul_IScalar a b = some z from h)

theorem checked_div_i32_val {a b z : Std.I32}
    (h : I32.checked_div a b = some z) : z.val = Int.tdiv a.val b.val :=
  checked_div_val (show core.num.checked_div_IScalar a b = some z from h)

theorem checked_add_u32_val {a b z : Std.U32}
    (h : U32.checked_add a b = some z) : z.val = a.val + b.val :=
  checked_add_uval (show core.num.checked_add_UScalar a b = some z from h)

theorem checked_sub_u32_val {a b z : Std.U32}
    (h : U32.checked_sub a b = some z) : z.val = a.val - b.val :=
  checked_sub_uval (show core.num.checked_sub_UScalar a b = some z from h)

theorem checked_mul_u32_val {a b z : Std.U32}
    (h : U32.checked_mul a b = some z) : z.val = a.val * b.val :=
  checked_mul_uval (show core.num.checked_mul_UScalar a b = some z from h)

theorem checked_div_u32_val {a b z : Std.U32}
    (h : U32.checked_div a b = some z) : z.val = a.val / b.val :=
  checked_div_uval (show core.num.checked_div_UScalar a b = some z from h)

theorem checked_add_i64_val {a b z : Std.I64}
    (h : I64.checked_add a b = some z) : z.val = a.val + b.val :=
  checked_add_val (show core.num.checked_add_IScalar a b = some z from h)

theorem checked_sub_i64_val {a b z : Std.I64}
    (h : I64.checked_sub a b = some z) : z.val = a.val - b.val :=
  checked_sub_val (show core.num.checked_sub_IScalar a b = some z from h)

theorem checked_mul_i64_val {a b z : Std.I64}
    (h : I64.checked_mul a b = some z) : z.val = a.val * b.val :=
  checked_mul_val (show core.num.checked_mul_IScalar a b = some z from h)

theorem checked_div_i64_val {a b z : Std.I64}
    (h : I64.checked_div a b = some z) : z.val = Int.tdiv a.val b.val :=
  checked_div_val (show core.num.checked_div_IScalar a b = some z from h)

theorem checked_div_i64_ne_zero {a b z : Std.I64}
    (h : I64.checked_div a b = some z) : b.val ≠ 0 :=
  checked_div_ne_zero (show core.num.checked_div_IScalar a b = some z from h)

theorem checked_add_u64_val {a b z : Std.U64}
    (h : U64.checked_add a b = some z) : z.val = a.val + b.val :=
  checked_add_uval (show core.num.checked_add_UScalar a b = some z from h)

theorem checked_sub_u64_val {a b z : Std.U64}
    (h : U64.checked_sub a b = some z) : z.val = a.val - b.val :=
  checked_sub_uval (show core.num.checked_sub_UScalar a b = some z from h)

theorem checked_mul_u64_val {a b z : Std.U64}
    (h : U64.checked_mul a b = some z) : z.val = a.val * b.val :=
  checked_mul_uval (show core.num.checked_mul_UScalar a b = some z from h)

theorem checked_div_u64_val {a b z : Std.U64}
    (h : U64.checked_div a b = some z) : z.val = a.val / b.val :=
  checked_div_uval (show core.num.checked_div_UScalar a b = some z from h)

theorem checked_div_u64_ne_zero {a b z : Std.U64}
    (h : U64.checked_div a b = some z) : b.val ≠ 0 :=
  checked_div_uval_ne_zero (show core.num.checked_div_UScalar a b = some z from h)

theorem checked_mul_i128_val {a b z : Std.I128}
    (h : I128.checked_mul a b = some z) : z.val = a.val * b.val :=
  checked_mul_val (show core.num.checked_mul_IScalar a b = some z from h)

theorem checked_div_i128_val {a b z : Std.I128}
    (h : I128.checked_div a b = some z) : z.val = Int.tdiv a.val b.val :=
  checked_div_val (show core.num.checked_div_IScalar a b = some z from h)

theorem checked_div_i128_ne_zero {a b z : Std.I128}
    (h : I128.checked_div a b = some z) : b.val ≠ 0 :=
  checked_div_ne_zero (show core.num.checked_div_IScalar a b = some z from h)

theorem checked_add_u128_val {a b z : Std.U128}
    (h : U128.checked_add a b = some z) : z.val = a.val + b.val :=
  checked_add_uval (show core.num.checked_add_UScalar a b = some z from h)

theorem checked_sub_u128_val {a b z : Std.U128}
    (h : U128.checked_sub a b = some z) : z.val = a.val - b.val :=
  checked_sub_uval (show core.num.checked_sub_UScalar a b = some z from h)

theorem checked_mul_u128_val {a b z : Std.U128}
    (h : U128.checked_mul a b = some z) : z.val = a.val * b.val :=
  checked_mul_uval (show core.num.checked_mul_UScalar a b = some z from h)

theorem checked_div_u128_val {a b z : Std.U128}
    (h : U128.checked_div a b = some z) : z.val = a.val / b.val :=
  checked_div_uval (show core.num.checked_div_UScalar a b = some z from h)

theorem checked_div_u128_ne_zero {a b z : Std.U128}
    (h : U128.checked_div a b = some z) : b.val ≠ 0 :=
  checked_div_uval_ne_zero (show core.num.checked_div_UScalar a b = some z from h)

theorem iscalar_add_eq_ok {ty} {a b z : IScalar ty}
    (h : IScalar.add a b = ok z) : z.val = a.val + b.val := by
  have hs := IScalar.add_equiv a b
  have hEq : a + b = IScalar.add a b := rfl
  rw [hEq, h] at hs
  exact hs.2.1

theorem iscalar_sub_eq_ok {ty} {a b z : IScalar ty}
    (h : IScalar.sub a b = ok z) : z.val = a.val - b.val := by
  have hs := IScalar.sub_equiv a b
  have hEq : a - b = IScalar.sub a b := rfl
  rw [hEq, h] at hs
  exact hs.2.1

theorem iscalar_mul_eq_ok {ty} {a b z : IScalar ty}
    (h : IScalar.mul a b = ok z) : z.val = a.val * b.val := by
  have hs := IScalar.mul_equiv a b
  rw [h] at hs
  exact hs.2.2.1

theorem iscalar_div_eq_ok {ty} {a b z : IScalar ty}
    (hb : b.val ≠ 0) (hnov : ¬ (a.val = IScalar.min ty ∧ b.val = -1))
    (h : IScalar.div a b = ok z) : z.val = Int.tdiv a.val b.val := by
  obtain ⟨q, hq, hqv, _⟩ := IScalar.div_bv_spec (x := a) (y := b) hb hnov
  have hdiv : a / b = IScalar.div a b := rfl
  rw [hdiv, h] at hq
  simp only [ok.injEq] at hq
  subst hq
  simpa using hqv

theorem uscalar_add_eq_ok {ty} {a b z : UScalar ty}
    (h : UScalar.add a b = ok z) : z.val = a.val + b.val := by
  have hs := UScalar.add_equiv a b
  have hEq : a + b = UScalar.add a b := rfl
  rw [hEq, h] at hs
  exact hs.2.1

theorem uscalar_sub_eq_ok {ty} {a b z : UScalar ty}
    (h : UScalar.sub a b = ok z) : z.val = a.val - b.val := by
  have hs := UScalar.sub_equiv a b
  have hEq : a - b = UScalar.sub a b := rfl
  rw [hEq, h] at hs
  have hSub : a.val = z.val + b.val := hs.2.1
  omega

theorem uscalar_mul_eq_ok {ty} {a b z : UScalar ty}
    (h : UScalar.mul a b = ok z) : z.val = a.val * b.val := by
  have hs := UScalar.mul_equiv a b
  rw [h] at hs
  exact hs.2.1

theorem uscalar_div_eq_ok {ty} {a b z : UScalar ty}
    (hb : b.val ≠ 0) (h : UScalar.div a b = ok z) : z.val = a.val / b.val := by
  obtain ⟨q, hq, hqv, _⟩ := UScalar.div_bv_spec (x := a) (y := b) hb
  have hdiv : a / b = UScalar.div a b := rfl
  rw [hdiv, h] at hq
  simp only [ok.injEq] at hq
  subst hq
  simpa using hqv

/-! ### `I256` and `U256` Checked & Trapping Arithmetic Unpackers -/

theorem checked_add_i256_val {a b z : SdkModels.I256.T}
    (h : SdkModels.I256.checked_add a b = ok (some z)) : z = a + b :=
  ((SdkModels.I256.checked_add_eq_some_iff a b z).mp h).2

theorem checked_sub_i256_val {a b z : SdkModels.I256.T}
    (h : SdkModels.I256.checked_sub a b = ok (some z)) : z = a - b :=
  ((SdkModels.I256.checked_sub_eq_some_iff a b z).mp h).2

theorem checked_mul_i256_val {a b z : SdkModels.I256.T}
    (h : SdkModels.I256.checked_mul a b = ok (some z)) : z = a * b :=
  ((SdkModels.I256.checked_mul_eq_some_iff a b z).mp h).2

theorem checked_div_i256_val {a b z : SdkModels.I256.T}
    (h : SdkModels.I256.checked_div a b = ok (some z)) : z = Int.tdiv a b :=
  ((SdkModels.I256.checked_div_eq_some_iff a b z).mp h).2.2

theorem checked_div_i256_ne_zero {a b z : SdkModels.I256.T}
    (h : SdkModels.I256.checked_div a b = ok (some z)) : b ≠ 0 :=
  ((SdkModels.I256.checked_div_eq_some_iff a b z).mp h).1

theorem add_i256_val {a b z : SdkModels.I256.T}
    (h : SdkModels.I256.add a b = ok z) : z = a + b :=
  ((SdkModels.I256.add_ok_iff a b z).mp h).2

theorem sub_i256_val {a b z : SdkModels.I256.T}
    (h : SdkModels.I256.sub a b = ok z) : z = a - b :=
  ((SdkModels.I256.sub_ok_iff a b z).mp h).2

theorem mul_i256_val {a b z : SdkModels.I256.T}
    (h : SdkModels.I256.mul a b = ok z) : z = a * b :=
  ((SdkModels.I256.mul_ok_iff a b z).mp h).2

theorem div_i256_val {a b z : SdkModels.I256.T}
    (h : SdkModels.I256.div a b = ok z) : z = Int.tdiv a b :=
  ((SdkModels.I256.div_ok_iff a b z).mp h).2.2

theorem div_i256_ne_zero {a b z : SdkModels.I256.T}
    (h : SdkModels.I256.div a b = ok z) : b ≠ 0 :=
  ((SdkModels.I256.div_ok_iff a b z).mp h).1

theorem from_i32_i256_val {Env : Type _} {env : Env} {i : Std.I32} {z : SdkModels.I256.T}
    (h : SdkModels.I256.from_i32 env i = ok z) : z = i.val := by
  simpa [SdkModels.I256.from_i32] using h.symm

theorem from_i128_i256_val {Env : Type _} {env : Env} {i : Std.I128} {z : SdkModels.I256.T}
    (h : SdkModels.I256.from_i128 env i = ok z) : z = i.val := by
  simpa [SdkModels.I256.from_i128] using h.symm

theorem from_u128_i256_val {Env : Type _} {env : Env} {u : Std.U128} {z : SdkModels.I256.T}
    (h : SdkModels.I256.from_u128 env u = ok z) : z = u.val := by
  simpa [SdkModels.I256.from_u128] using h.symm

theorem to_i128_i256_val {v : SdkModels.I256.T} {r : Std.I128}
    (h : SdkModels.I256.to_i128 v = ok (some r)) : r.val = v :=
  (SdkModels.I256.to_i128_some_iff v r).mp h

theorem checked_add_u256_val {a b z : SdkModels.U256.T}
    (h : SdkModels.U256.checked_add a b = ok (some z)) : z = a + b :=
  ((SdkModels.U256.checked_add_eq_some_iff a b z).mp h).2

theorem checked_sub_u256_val {a b z : SdkModels.U256.T}
    (h : SdkModels.U256.checked_sub a b = ok (some z)) : z = a - b :=
  ((SdkModels.U256.checked_sub_eq_some_iff a b z).mp h).2

theorem checked_mul_u256_val {a b z : SdkModels.U256.T}
    (h : SdkModels.U256.checked_mul a b = ok (some z)) : z = a * b :=
  ((SdkModels.U256.checked_mul_eq_some_iff a b z).mp h).2

theorem checked_div_u256_val {a b z : SdkModels.U256.T}
    (h : SdkModels.U256.checked_div a b = ok (some z)) : z = a / b :=
  ((SdkModels.U256.checked_div_eq_some_iff a b z).mp h).2

theorem checked_div_u256_ne_zero {a b z : SdkModels.U256.T}
    (h : SdkModels.U256.checked_div a b = ok (some z)) : b ≠ 0 :=
  ((SdkModels.U256.checked_div_eq_some_iff a b z).mp h).1

theorem add_u256_val {a b z : SdkModels.U256.T}
    (h : SdkModels.U256.add a b = ok z) : z = a + b :=
  ((SdkModels.U256.add_ok_iff a b z).mp h).2

theorem sub_u256_val {a b z : SdkModels.U256.T}
    (h : SdkModels.U256.sub a b = ok z) : z = a - b :=
  ((SdkModels.U256.sub_ok_iff a b z).mp h).2

theorem mul_u256_val {a b z : SdkModels.U256.T}
    (h : SdkModels.U256.mul a b = ok z) : z = a * b :=
  ((SdkModels.U256.mul_ok_iff a b z).mp h).2

theorem div_u256_val {a b z : SdkModels.U256.T}
    (h : SdkModels.U256.div a b = ok z) : z = a / b :=
  ((SdkModels.U256.div_ok_iff a b z).mp h).2

theorem div_u256_ne_zero {a b z : SdkModels.U256.T}
    (h : SdkModels.U256.div a b = ok z) : b ≠ 0 :=
  ((SdkModels.U256.div_ok_iff a b z).mp h).1

theorem from_u32_u256_val {Env : Type _} {env : Env} {u : Std.U32} {z : SdkModels.U256.T}
    (h : SdkModels.U256.from_u32 env u = ok z) : z = u.val := by
  simpa [SdkModels.U256.from_u32] using h.symm

theorem from_u128_u256_val {Env : Type _} {env : Env} {u : Std.U128} {z : SdkModels.U256.T}
    (h : SdkModels.U256.from_u128 env u = ok z) : z = u.val := by
  simpa [SdkModels.U256.from_u128] using h.symm

theorem to_u128_u256_val {v : SdkModels.U256.T} {r : Std.U128}
    (h : SdkModels.U256.to_u128 v = ok (some r)) : r.val = v := by
  unfold SdkModels.U256.to_u128 at h
  simp only [ok.injEq] at h
  have hspec := UScalar.tryMkOpt_eq .U128 v
  rw [h] at hspec
  exact hspec.1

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
    (``Aeneas.Std.core.num.checked_mul_IScalar, ``SorobanLeanAeneas.DraftBridge.checked_mul_val),
    (``Aeneas.Std.core.num.checked_div_IScalar, ``SorobanLeanAeneas.DraftBridge.checked_div_val),
    (``Aeneas.Std.core.num.checked_add_UScalar, ``SorobanLeanAeneas.DraftBridge.checked_add_uval),
    (``Aeneas.Std.core.num.checked_sub_UScalar, ``SorobanLeanAeneas.DraftBridge.checked_sub_uval),
    (``Aeneas.Std.core.num.checked_mul_UScalar, ``SorobanLeanAeneas.DraftBridge.checked_mul_uval),
    (``Aeneas.Std.core.num.checked_div_UScalar, ``SorobanLeanAeneas.DraftBridge.checked_div_uval),
    (``Aeneas.Std.I32.checked_add, ``SorobanLeanAeneas.DraftBridge.checked_add_i32_val),
    (``Aeneas.Std.I32.checked_sub, ``SorobanLeanAeneas.DraftBridge.checked_sub_i32_val),
    (``Aeneas.Std.I32.checked_mul, ``SorobanLeanAeneas.DraftBridge.checked_mul_i32_val),
    (``Aeneas.Std.I32.checked_div, ``SorobanLeanAeneas.DraftBridge.checked_div_i32_val),
    (``Aeneas.Std.U32.checked_add, ``SorobanLeanAeneas.DraftBridge.checked_add_u32_val),
    (``Aeneas.Std.U32.checked_sub, ``SorobanLeanAeneas.DraftBridge.checked_sub_u32_val),
    (``Aeneas.Std.U32.checked_mul, ``SorobanLeanAeneas.DraftBridge.checked_mul_u32_val),
    (``Aeneas.Std.U32.checked_div, ``SorobanLeanAeneas.DraftBridge.checked_div_u32_val),
    (``Aeneas.Std.I64.checked_add, ``SorobanLeanAeneas.DraftBridge.checked_add_i64_val),
    (``Aeneas.Std.I64.checked_sub, ``SorobanLeanAeneas.DraftBridge.checked_sub_i64_val),
    (``Aeneas.Std.I64.checked_mul, ``SorobanLeanAeneas.DraftBridge.checked_mul_i64_val),
    (``Aeneas.Std.I64.checked_div, ``SorobanLeanAeneas.DraftBridge.checked_div_i64_val),
    (``Aeneas.Std.U64.checked_add, ``SorobanLeanAeneas.DraftBridge.checked_add_u64_val),
    (``Aeneas.Std.U64.checked_sub, ``SorobanLeanAeneas.DraftBridge.checked_sub_u64_val),
    (``Aeneas.Std.U64.checked_mul, ``SorobanLeanAeneas.DraftBridge.checked_mul_u64_val),
    (``Aeneas.Std.U64.checked_div, ``SorobanLeanAeneas.DraftBridge.checked_div_u64_val),
    (``Aeneas.Std.I128.checked_add, ``SorobanLeanAeneas.DraftBridge.checked_add_i128_val),
    (``Aeneas.Std.I128.checked_sub, ``SorobanLeanAeneas.DraftBridge.checked_sub_i128_val),
    (``Aeneas.Std.I128.checked_mul, ``SorobanLeanAeneas.DraftBridge.checked_mul_i128_val),
    (``Aeneas.Std.I128.checked_div, ``SorobanLeanAeneas.DraftBridge.checked_div_i128_val),
    (``Aeneas.Std.U128.checked_add, ``SorobanLeanAeneas.DraftBridge.checked_add_u128_val),
    (``Aeneas.Std.U128.checked_sub, ``SorobanLeanAeneas.DraftBridge.checked_sub_u128_val),
    (``Aeneas.Std.U128.checked_mul, ``SorobanLeanAeneas.DraftBridge.checked_mul_u128_val),
    (``Aeneas.Std.U128.checked_div, ``SorobanLeanAeneas.DraftBridge.checked_div_u128_val),
    (``Aeneas.Std.IScalar.add, ``SorobanLeanAeneas.DraftBridge.iscalar_add_eq_ok),
    (``Aeneas.Std.IScalar.sub, ``SorobanLeanAeneas.DraftBridge.iscalar_sub_eq_ok),
    (``Aeneas.Std.IScalar.mul, ``SorobanLeanAeneas.DraftBridge.iscalar_mul_eq_ok),
    (``Aeneas.Std.UScalar.add, ``SorobanLeanAeneas.DraftBridge.uscalar_add_eq_ok),
    (``Aeneas.Std.UScalar.sub, ``SorobanLeanAeneas.DraftBridge.uscalar_sub_eq_ok),
    (``Aeneas.Std.UScalar.mul, ``SorobanLeanAeneas.DraftBridge.uscalar_mul_eq_ok),
    (``SorobanLeanAeneas.SdkModels.I256.checked_add, ``SorobanLeanAeneas.DraftBridge.checked_add_i256_val),
    (``SorobanLeanAeneas.SdkModels.I256.checked_sub, ``SorobanLeanAeneas.DraftBridge.checked_sub_i256_val),
    (``SorobanLeanAeneas.SdkModels.I256.checked_mul, ``SorobanLeanAeneas.DraftBridge.checked_mul_i256_val),
    (``SorobanLeanAeneas.SdkModels.I256.checked_div, ``SorobanLeanAeneas.DraftBridge.checked_div_i256_val),
    (``SorobanLeanAeneas.SdkModels.I256.add, ``SorobanLeanAeneas.DraftBridge.add_i256_val),
    (``SorobanLeanAeneas.SdkModels.I256.sub, ``SorobanLeanAeneas.DraftBridge.sub_i256_val),
    (``SorobanLeanAeneas.SdkModels.I256.mul, ``SorobanLeanAeneas.DraftBridge.mul_i256_val),
    (``SorobanLeanAeneas.SdkModels.I256.div, ``SorobanLeanAeneas.DraftBridge.div_i256_val),
    (``SorobanLeanAeneas.SdkModels.I256.from_i32, ``SorobanLeanAeneas.DraftBridge.from_i32_i256_val),
    (``SorobanLeanAeneas.SdkModels.I256.from_i128, ``SorobanLeanAeneas.DraftBridge.from_i128_i256_val),
    (``SorobanLeanAeneas.SdkModels.I256.from_u128, ``SorobanLeanAeneas.DraftBridge.from_u128_i256_val),
    (``SorobanLeanAeneas.SdkModels.I256.to_i128, ``SorobanLeanAeneas.DraftBridge.to_i128_i256_val),
    (``SorobanLeanAeneas.SdkModels.U256.checked_add, ``SorobanLeanAeneas.DraftBridge.checked_add_u256_val),
    (``SorobanLeanAeneas.SdkModels.U256.checked_sub, ``SorobanLeanAeneas.DraftBridge.checked_sub_u256_val),
    (``SorobanLeanAeneas.SdkModels.U256.checked_mul, ``SorobanLeanAeneas.DraftBridge.checked_mul_u256_val),
    (``SorobanLeanAeneas.SdkModels.U256.checked_div, ``SorobanLeanAeneas.DraftBridge.checked_div_u256_val),
    (``SorobanLeanAeneas.SdkModels.U256.add, ``SorobanLeanAeneas.DraftBridge.add_u256_val),
    (``SorobanLeanAeneas.SdkModels.U256.sub, ``SorobanLeanAeneas.DraftBridge.sub_u256_val),
    (``SorobanLeanAeneas.SdkModels.U256.mul, ``SorobanLeanAeneas.DraftBridge.mul_u256_val),
    (``SorobanLeanAeneas.SdkModels.U256.div, ``SorobanLeanAeneas.DraftBridge.div_u256_val),
    (``SorobanLeanAeneas.SdkModels.U256.from_u32, ``SorobanLeanAeneas.DraftBridge.from_u32_u256_val),
    (``SorobanLeanAeneas.SdkModels.U256.from_u128, ``SorobanLeanAeneas.DraftBridge.from_u128_u256_val),
    (``SorobanLeanAeneas.SdkModels.U256.to_u128, ``SorobanLeanAeneas.DraftBridge.to_u128_u256_val)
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

#assert_module_standard_axioms
