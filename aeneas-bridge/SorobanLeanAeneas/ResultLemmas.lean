import Aeneas

/-! # Shared Aeneas `Result` & Scalar Lemmas

Lightweight Aeneas-only helper lemmas (no `SorobanLean` dependency, no root-namespace
declarations) for unpacking `Result` monadic binds, `massert`, `IScalar`/`UScalar` bounds,
checked `I128` arithmetic, `Option.unwrap_or_else` inversion, and `i128::from(u32)`.
-/

namespace SorobanLeanAeneas.ResultLemmas

open Aeneas Aeneas.Std Result

/-! ## 1. Monadic `Result` & `massert` Helpers -/

theorem bind_eq_ok {α β : Type _} {m : Result α} {k : α → Result β} {y : β}
    (h : (do let x ← m; k x) = ok y) : ∃ x, m = ok x ∧ k x = ok y := by
  cases m <;> simp_all

theorem result_bind_ok {α β : Type _} {x : Result α} {f : α → Result β} {b : β}
    (h : (do let a ← x; f a) = ok b) : ∃ a, x = ok a ∧ f a = ok b :=
  bind_eq_ok h

theorem spec_imp_eq_ok {α : Type _} {m : Result α} {P : α → Prop}
    (h : m ⦃ x => P x ⦄) : ∃ x, m = ok x ∧ P x := by
  cases m <;> simp_all

theorem massert_eq_ok {P : Prop} [Decidable P] (h : massert P = ok ()) : P := by
  by_contra hnp
  simp [massert, hnp] at h

theorem massert_eq_fail {P : Prop} [Decidable P] (hnp : ¬ P) :
    massert P = fail .assertionFailure := by
  simp [massert, hnp]

theorem unwrap_or_else_eq_ok {α F : Type _} {unwrap : Option α → F → Result α}
    {o : Option α} {f : F} {r : α}
    (hSome : ∀ x, unwrap (some x) f = ok x)
    (hNone : ∀ x, unwrap none f ≠ ok x)
    (h : unwrap o f = ok r) :
    o = some r := by
  cases o with
  | none => exact absurd h (hNone r)
  | some x => rw [hSome] at h; simp only [ok.injEq] at h; rw [h]

/-! ## 2. Scalar Bounds & `IScalar.tryMk` / `tryMkOpt` -/

theorem i128_bounds (x : Std.I128) : -2^127 ≤ x.val ∧ x.val < 2^127 := by
  have h1 := x.hBounds
  simp only [IScalarTy.numBits] at h1
  omega

theorem u32_bounds (x : Std.U32) : 0 ≤ x.val ∧ x.val < 2^32 := by
  have h1 := x.hBounds
  simp only [UScalarTy.numBits] at h1
  omega

theorem tryMkOpt_i128_of_bounds {v : Int} (hlo : -2^127 ≤ v) (hhi : v < 2^127) :
    ∃ z : Std.I128, IScalar.tryMkOpt .I128 v = some z ∧ z.val = v := by
  have hspec := IScalar.tryMkOpt_eq .I128 v
  cases hopt : IScalar.tryMkOpt .I128 v with
  | none =>
    rw [hopt] at hspec
    exfalso; apply hspec
    simp only [IScalar.inBounds, IScalarTy.numBits]
    omega
  | some z =>
    rw [hopt] at hspec
    exact ⟨z, rfl, hspec.1⟩

theorem tryMkOpt_i128_eq {v : Int} {c : Std.I128} (h : v = c.val) :
    IScalar.tryMkOpt .I128 v = some c := by
  have hc := i128_bounds c
  obtain ⟨z, hz, hzv⟩ := tryMkOpt_i128_of_bounds (v := v) (by omega) (by omega)
  have hzc : z = c := IScalar.eq_of_val_eq (by omega)
  rwa [hzc] at hz

theorem tryMk_i128_eq_ok {v : Int} {r : Std.I128} (h : IScalar.tryMk .I128 v = ok r) :
    r.val = v := by
  unfold IScalar.tryMk at h
  have hspec := IScalar.tryMkOpt_eq .I128 v
  cases hopt : IScalar.tryMkOpt .I128 v with
  | none => rw [hopt] at h; simp [Result.ofOption] at h
  | some z =>
    rw [hopt] at h hspec
    simp only [Result.ofOption, ok.injEq] at h
    subst h
    exact hspec.1

theorem tryMk_i128_ok {v : Int} {c : Std.I128} (h : v = c.val) :
    IScalar.tryMk .I128 v = ok c := by
  simp [IScalar.tryMk, tryMkOpt_i128_eq h, Result.ofOption]

/-! ## 3. `U32` & `I128` Arithmetic, Casts, and Checked Operations -/

theorem u32_mul_ok (a b c : Std.U32) (h : a.val * b.val = c.val) :
    a * b = ok c := by
  have hlt : a.val * b.val ≤ UScalar.max .U32 := by
    have := c.hBounds; simp only [UScalar.max, UScalarTy.numBits] at this ⊢; omega
  obtain ⟨z, hz, hv⟩ := spec_imp_eq_ok (UScalar.mul_bv_spec (x := a) (y := b) hlt)
  have hzc : z = c := by apply UScalar.eq_of_val_eq; omega
  rw [hz, hzc]

theorem i128_add_eq_ok {a b r : Std.I128} (h : (a + b) = ok r) :
    r.val = a.val + b.val :=
  tryMk_i128_eq_ok h

theorem i128_sub_eq_ok {a b r : Std.I128} (h : (a - b) = ok r) :
    r.val = a.val - b.val :=
  tryMk_i128_eq_ok h

theorem i128_mul_eq_ok {a b r : Std.I128} (h : (a * b) = ok r) :
    r.val = a.val * b.val :=
  tryMk_i128_eq_ok h

theorem i128_div_eq_ok_of_nonneg_pos {a b r : Std.I128}
    (ha : 0 ≤ a.val) (hb : 0 < b.val) (h : (a / b) = ok r) :
    r.val = a.val / b.val := by
  obtain ⟨q, hq, hqv, _⟩ := IScalar.div_bv_spec (x := a) (y := b)
    (by omega) (by intro _; omega)
  rw [hq] at h
  simp only [ok.injEq] at h
  subst h
  have ht : q.val = Int.tdiv a.val b.val := by simpa using hqv
  rw [ht, Int.tdiv_eq_ediv_of_nonneg ha]

theorem i128_max_val (a b : Std.I128) :
    (core.cmp.impls.OrdI128.max a b).val = max a.val b.val := by
  simp

theorem u32_hcast_i128_val (x : Std.U32) :
    (UScalar.hcast .I128 x).val = (x.val : Int) := by
  have hx := u32_bounds x
  have hspec := UScalar.hcast_inBounds_spec (src_ty := .U32) (tgt_ty := .I128) x (by
    simp only [IScalar.max_IScalarTy_I128_eq, I128.max, I128.numBits, IScalarTy.numBits]
    omega)
  obtain ⟨y, hy, hyv⟩ := spec_imp_eq_ok hspec
  simp only [lift, ok.injEq] at hy
  subst hy
  exact hyv

theorem i128_sub_ok (a b c : Std.I128) (h : a.val - b.val = c.val) :
    a - b = ok c :=
  tryMk_i128_ok h

theorem i128_div_ok (a b c : Std.I128) (ha : 0 ≤ a.val) (hb : 0 < b.val)
    (h : a.val / b.val = c.val) : a / b = ok c := by
  obtain ⟨z, hz, hzv, _⟩ := IScalar.div_bv_spec (x := a) (y := b)
    (by omega) (by intro _; omega)
  have ht : z.val = a.val / b.val := by
    have : z.val = Int.tdiv a.val b.val := by simpa using hzv
    rw [this, Int.tdiv_eq_ediv_of_nonneg ha]
  have hzc : z = c := IScalar.eq_of_val_eq (by omega)
  rw [hz, hzc]

private theorem i128_checked_op_some {opt : Option Std.I128} {v : Int} {c : Std.I128}
    (h : v = c.val)
    (hNone : opt = none → ¬ (I128.min ≤ v ∧ v ≤ I128.max))
    (hSome : ∀ z, opt = some z → z.val = v) :
    opt = some c := by
  have hc := c.hBounds
  cases ho : opt with
  | none =>
    have hOut := hNone ho
    simp only [I128.min, I128.max, I128.numBits, IScalarTy.numBits] at hOut hc
    omega
  | some z =>
    congr 1
    exact IScalar.eq_of_val_eq (by have := hSome z ho; omega)

theorem i128_checked_add_some (a b c : Std.I128) (h : a.val + b.val = c.val) :
    I128.checked_add a b = some c := by
  have hs := I128.checked_add_bv_spec a b
  rw [show I128.checked_add a b = core.num.checked_add_IScalar a b from rfl]
  refine i128_checked_op_some h ?_ ?_
  · intro ho; rw [ho] at hs; exact hs
  · intro z ho; rw [ho] at hs; exact hs.2.2.1

theorem i128_checked_sub_some (a b c : Std.I128) (h : a.val - b.val = c.val) :
    I128.checked_sub a b = some c := by
  have hs := I128.checked_sub_bv_spec a b
  rw [show I128.checked_sub a b = core.num.checked_sub_IScalar a b from rfl]
  refine i128_checked_op_some h ?_ ?_
  · intro ho; rw [ho] at hs; exact hs
  · intro z ho; rw [ho] at hs; exact hs.2.2.1

theorem i128_checked_mul_some (a b c : Std.I128) (h : a.val * b.val = c.val) :
    I128.checked_mul a b = some c := by
  have hs := I128.checked_mul_bv_spec a b
  rw [show I128.checked_mul a b = core.num.checked_mul_IScalar a b from rfl]
  refine i128_checked_op_some h ?_ ?_
  · intro ho; rw [ho] at hs; exact hs
  · intro z ho; rw [ho] at hs; exact hs.2.2.1

theorem unwrap_or_else_checked_add_eq_ok {F : Type _}
    {unwrap : Option Std.I128 → F → Result Std.I128}
    {a b r : Std.I128} {f : F}
    (hSome : ∀ x, unwrap (some x) f = ok x)
    (hNone : ∀ x, unwrap none f ≠ ok x)
    (h : unwrap (I128.checked_add a b) f = ok r) :
    r.val = a.val + b.val := by
  have hOpt := unwrap_or_else_eq_ok hSome hNone h
  have hs := I128.checked_add_bv_spec a b
  rw [show I128.checked_add a b = core.num.checked_add_IScalar a b from rfl] at hOpt
  rw [hOpt] at hs
  exact hs.2.2.1

theorem unwrap_or_else_checked_sub_eq_ok {F : Type _}
    {unwrap : Option Std.I128 → F → Result Std.I128}
    {a b r : Std.I128} {f : F}
    (hSome : ∀ x, unwrap (some x) f = ok x)
    (hNone : ∀ x, unwrap none f ≠ ok x)
    (h : unwrap (I128.checked_sub a b) f = ok r) :
    r.val = a.val - b.val := by
  have hOpt := unwrap_or_else_eq_ok hSome hNone h
  have hs := I128.checked_sub_bv_spec a b
  rw [show I128.checked_sub a b = core.num.checked_sub_IScalar a b from rfl] at hOpt
  rw [hOpt] at hs
  exact hs.2.2.1

theorem unwrap_or_else_checked_mul_eq_ok {F : Type _}
    {unwrap : Option Std.I128 → F → Result Std.I128}
    {a b r : Std.I128} {f : F}
    (hSome : ∀ x, unwrap (some x) f = ok x)
    (hNone : ∀ x, unwrap none f ≠ ok x)
    (h : unwrap (I128.checked_mul a b) f = ok r) :
    r.val = a.val * b.val := by
  have hOpt := unwrap_or_else_eq_ok hSome hNone h
  have hs := I128.checked_mul_bv_spec a b
  rw [show I128.checked_mul a b = core.num.checked_mul_IScalar a b from rfl] at hOpt
  rw [hOpt] at hs
  exact hs.2.2.1

/-! ## 4. `i128::from(u32)` Helpers

Stated directly over `IScalar.tryMk .I128 (x.val : Int)`, which is definitionally equal to
`I128.Insts.CoreConvertFromU32.from x` in both `CoreModels` and per-crate `FunsExternal`.
-/

theorem i128_from_u32_eq_ok {x : Std.U32} {y : Std.I128}
    (h : IScalar.tryMk .I128 (x.val : Int) = ok y) :
    y.val = (x.val : Int) :=
  tryMk_i128_eq_ok h

theorem i128_from_u32_ok (x : Std.U32) (y : Std.I128) (h : (x.val : Int) = y.val) :
    IScalar.tryMk .I128 (x.val : Int) = ok y :=
  tryMk_i128_ok h

theorem i128_from_u32_spec (x : Std.U32) :
    IScalar.tryMk .I128 (x.val : Int) ⦃ r => r.val = (x.val : Int) ⦄ := by
  have hx := u32_bounds x
  obtain ⟨z, hz, hzv⟩ := tryMkOpt_i128_of_bounds (v := (x.val : Int)) (by omega) (by omega)
  rw [IScalar.tryMk, hz]
  simpa [Result.ofOption] using hzv

end SorobanLeanAeneas.ResultLemmas
