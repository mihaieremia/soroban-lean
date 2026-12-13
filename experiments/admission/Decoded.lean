import Check

namespace Adm
open Aeneas Aeneas.Std srbl_abi SorobanLean.Host SorobanLean.Host.Value

/-- Nine low-to-high six-bit digits, including any embedded zero digits. -/
def digits : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, b => b % 64 :: digits n (b / 64)

/-- The payload is described by mathematical integer values and symbol bytes.
    Object handles are outside this relation. -/
def Payload (w : Word) (v : RuntimeVal) : Prop :=
  let t := (rawTag w).toNat
  match v with
  | .bool b => t = (if b then 1 else 0) ∧ body w = 0
  | .void => t = 2 ∧ body w = 0
  | .error e => t = 3 ∧ e.kind.toNat = (minor w).toNat ∧ e.code.toBitVec = major w ∧
      e.kind ≤ 9 ∧ (e.kind = 0 ∨ e.code ≤ 9)
  | .u32 b => t = 4 ∧ minor w = 0 ∧ b.toNat = (major w).toNat
  | .i32 b => t = 5 ∧ minor w = 0 ∧ b.toInt = (major w).toInt
  | .u64 b => t = 6 ∧ b.toNat = (body w).toNat
  | .i64 b => t = 7 ∧ b.toInt = (body w).toInt
  | .timepoint b => t = 8 ∧ b.toNat = (body w).toNat
  | .duration b => t = 9 ∧ b.toNat = (body w).toNat
  | .int128 .unsigned b => t = 10 ∧ b.toNat = (body w).toNat
  | .int128 .signed b => t = 11 ∧ b.toInt = (body w).toInt
  | .int256 .unsigned b => t = 12 ∧ b.toNat = (body w).toNat
  | .int256 .signed b => t = 13 ∧ b.toInt = (body w).toInt
  | .symbol bytes => t = 14 ∧ (body w).toNat < 2 ^ 54 ∧
      bytes.data = ((digits 9 (body w).toNat).reverse.filterMap SymbolCodec.decodeCode).toArray
  | _ => False

theorem payload (w : Word) (v : RuntimeVal) (h : GuestAbi.immediate w = .ok v) :
    Payload w v := by
  unfold GuestAbi.immediate at h
  split at h
  all_goals try dsimp only at h
  all_goals try split at h
  all_goals try contradiction
  all_goals try (cases h; simp only [Payload]; exact ⟨by assumption, by assumption⟩)
  all_goals try (cases h; simp only [Payload]; exact ⟨by assumption, by assumption, trivial⟩)
  all_goals try (cases h; simp only [Payload]; exact ⟨by assumption, BitVec.toNat_setWidth_of_le (by decide)⟩)
  all_goals try (cases h; simp only [Payload]; exact ⟨by assumption, BitVec.toInt_signExtend_of_le (by decide)⟩)
  case h_4 =>
    rename_i tag validError
    cases h
    simp [GuestAbi.validError] at validError
    simp only [Payload]
    refine ⟨tag, ?_, trivial, validError⟩
    have bound := (minor w).isLt
    simp [Nat.toUInt32, Nat.mod_eq_of_lt (by omega : (minor w).toNat < 4294967296)]
  case h_15 =>
    rename_i tag
    simp only [SymbolCodec.decodeSmall] at h
    split at h
    · rename_i good
      cases h
      exact ⟨tag, good.2, rfl⟩
    · contradiction

theorem decoded (f : GuestAbi.Frame) (x : U64) (non : (rawTag x.bv).isObject = false) :
    good x = .ok true ↔ ∃ v, GuestAbi.admit f x.bv = .ok v ∧ Payload x.bv v := by
  rw [correct]
  simp only [valid, GuestAbi.admit, GuestAbi.translate, non,
    Bool.false_and, Bool.false_eq_true, ite_false, Result.ok.injEq]
  change (GuestAbi.immediate x.bv).toOption.isSome = true ↔
    ∃ v, GuestAbi.check f x.bv = .ok v ∧ Payload x.bv v
  simp only [GuestAbi.check, non, Bool.false_eq_true, ite_false]
  cases h : GuestAbi.immediate x.bv with
  | error e => simp [Except.toOption]
  | ok v => simp [Except.toOption, payload _ _ h]

end Adm
#assert_module_standard_axioms
#emit_soroban_theorem_type Adm.payload
#emit_soroban_theorem_type Adm.decoded
