import SorobanLean.Host.Int256Codec

namespace SorobanLean.Host.ScalarField

open Math (Word)

inductive Field where
  | bls12_381 | bn254
  deriving DecidableEq, Repr

/-- The scalar moduli in the pinned Arkworks 0.5 Fr configurations. -/
def Field.modulus : Field → Nat
  | .bls12_381 => 52435875175126190479447740508185965837690552500527637822603658699938581184513
  | .bn254 => 21888242871839275222246405745257275088548364400416034343698204186575808495617

theorem modulus_gt_one (field : Field) : 1 < field.modulus := by
  cases field <;> decide

theorem modulus_pos (field : Field) : 0 < field.modulus :=
  Nat.lt_trans (by decide) (modulus_gt_one field)

theorem modulus_fits (field : Field) : field.modulus < 2^256 := by
  cases field <;> decide

/-- Both host conversions reduce unsigned 256-bit values modulo the scalar order. -/
def residue (field : Field) (input : Word) : Nat := input.toNat % field.modulus

def encodeResidue (field : Field) (value : Nat) : Word :=
  BitVec.ofNat 256 (value % field.modulus)

@[simp] theorem encodeResidue_toNat (field : Field) (value : Nat) :
    (encodeResidue field value).toNat = value % field.modulus := by
  rw [encodeResidue, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  exact Nat.lt_trans (Nat.mod_lt _ (modulus_pos field)) (modulus_fits field)

theorem encodeResidue_lt (field : Field) (value : Nat) :
    (encodeResidue field value).toNat < field.modulus := by
  rw [encodeResidue_toNat]
  exact Nat.mod_lt _ (modulus_pos field)

theorem residue_pieces (field : Field) (hh hl lh ll : UInt64) :
    residue field (Int256Codec.obj_from_u256_pieces hh hl lh ll) =
      ((hh.toNat * 2^64 + hl.toNat) * 2^128 + (lh.toNat * 2^64 + ll.toNat)) % field.modulus := by
  rw [residue, Int256Codec.obj_from_u256_pieces_spec]

theorem encodeResidue_limbs (field : Field) (value : Nat) :
    let word := encodeResidue field value
    let n := value % field.modulus
    (Int256Codec.obj_to_u256_hi_hi word).toNat = n / 2^192 ∧
    (Int256Codec.obj_to_u256_hi_lo word).toNat = n / 2^128 % 2^64 ∧
    (Int256Codec.obj_to_u256_lo_hi word).toNat = n / 2^64 % 2^64 ∧
    (Int256Codec.obj_to_u256_lo_lo word).toNat = n % 2^64 := by
  simp only [Int256Codec.obj_to_u256_hi_hi_spec, Int256Codec.obj_to_u256_hi_lo_spec,
    Int256Codec.obj_to_u256_lo_hi_spec, Int256Codec.obj_to_u256_lo_lo_spec, encodeResidue_toNat,
    and_self]

def add (field : Field) (lhs rhs : Word) : Word :=
  encodeResidue field (lhs.toNat + rhs.toNat)

def sub (field : Field) (lhs rhs : Word) : Word :=
  encodeResidue field (residue field lhs + field.modulus - residue field rhs)

def mul (field : Field) (lhs rhs : Word) : Word :=
  encodeResidue field (lhs.toNat * rhs.toNat)

/-- Each recursive step halves the exponent and reduces its intermediate products. -/
def modPow (modulus base exponent : Nat) : Nat :=
  if exponent = 0 then 1 % modulus
  else
    let half := modPow modulus base (exponent / 2)
    let square := (half * half) % modulus
    if exponent % 2 = 0 then square else (square * (base % modulus)) % modulus
termination_by exponent
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem modPow_spec (modulus base exponent : Nat) :
    modPow modulus base exponent = base ^ exponent % modulus := by
  rw [modPow]
  split
  · rename_i zero
    simp [zero]
  · rename_i positive
    dsimp only
    rw [modPow_spec modulus base (exponent / 2)]
    simp only [Nat.mod_mul_mod, Nat.mul_mod_mod, ← Nat.pow_add]
    have splitExponent := Nat.mod_add_div exponent 2
    split
    · rename_i even
      congr 2
      omega
    · rw [← Nat.pow_succ]
      congr 2
      omega
termination_by exponent
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

def pow (field : Field) (base : Word) (exponent : BitVec 64) : Word :=
  encodeResidue field (modPow field.modulus base.toNat exponent.toNat)

theorem add_spec (field : Field) (lhs rhs : Word) :
    (add field lhs rhs).toNat = (residue field lhs + residue field rhs) % field.modulus := by
  rw [add, encodeResidue_toNat, Nat.add_mod]
  rfl

theorem sub_spec (field : Field) (lhs rhs : Word) :
    (sub field lhs rhs).toNat =
      (residue field lhs + field.modulus - residue field rhs) % field.modulus := by
  rw [sub, encodeResidue_toNat]

theorem mul_spec (field : Field) (lhs rhs : Word) :
    (mul field lhs rhs).toNat = (residue field lhs * residue field rhs) % field.modulus := by
  rw [mul, encodeResidue_toNat, Nat.mul_mod]
  rfl

theorem pow_spec (field : Field) (base : Word) (exponent : BitVec 64) :
    (pow field base exponent).toNat = base.toNat ^ exponent.toNat % field.modulus := by
  simp only [pow, encodeResidue_toNat, modPow_spec, Nat.mod_mod]

inductive InversionError where
  | invalidInput | internalError
  deriving DecidableEq, Repr

/-- Bézout coefficients for the unsigned inputs to the Euclidean algorithm. -/
private def bezout (left right : Nat) : Int × Int :=
  if right = 0 then (1, 0)
  else
    let (x, y) := bezout right (left % right)
    (y, x - (left / right : Nat) * y)
termination_by right
decreasing_by exact Nat.mod_lt _ (by omega)

private theorem bezout_spec (left right : Nat) :
    (left : Int) * (bezout left right).1 + (right : Int) * (bezout left right).2 =
      (left.gcd right : Int) := by
  rw [bezout]
  split
  · rename_i zero
    simp [zero]
  · rename_i positive
    have previousSpec := bezout_spec right (left % right)
    have decompose : (left % right : Nat) + (right : Int) * (left / right : Nat) = (left : Int) := by
      exact_mod_cast Nat.mod_add_div left right
    have gcd : left.gcd right = right.gcd (left % right) := by
      rw [Nat.gcd_comm left right, Nat.gcd_rec right left, Nat.gcd_comm]
    cases previous : bezout right (left % right) with
    | mk x y =>
      simp only [previous] at previousSpec ⊢
      rw [gcd, ← previousSpec, ← decompose]
      grind
termination_by right
decreasing_by exact Nat.mod_lt _ (by omega)

def inv (field : Field) (input : Word) : Except InversionError Word :=
  let value := residue field input
  if value = 0 then .error .invalidInput
  else if value.gcd field.modulus = 1 then
    let coefficient := (bezout value field.modulus).1
    .ok (encodeResidue field (coefficient % (field.modulus : Int)).toNat)
  else .error .internalError

theorem inv_zero (field : Field) (input : Word) (zero : residue field input = 0) :
    inv field input = .error .invalidInput := by
  simp [inv, zero]

theorem inv_nonzero_coprime (field : Field) (input : Word)
    (nonzero : residue field input ≠ 0) (coprime : (residue field input).gcd field.modulus = 1) :
    ∃ result, inv field input = .ok result := by
  simp [inv, nonzero, coprime]

theorem inv_spec (field : Field) (input result : Word) (success : inv field input = .ok result) :
    (residue field input * result.toNat) % field.modulus = 1 ∧ result.toNat < field.modulus := by
  let value := residue field input
  let modulus := field.modulus
  let coefficient := (bezout value modulus).1
  let reduced := (coefficient % (modulus : Int)).toNat
  have pos : 0 < (modulus : Int) := by
    exact_mod_cast modulus_pos field
  by_cases zero : value = 0
  · rw [inv_zero _ _ zero] at success
    contradiction
  by_cases coprime : value.gcd modulus = 1
  · have encoded : encodeResidue field reduced = result := by
      simpa [inv, ← show value = residue field input from rfl,
        ← show modulus = field.modulus from rfl, zero, coprime, reduced, coefficient] using success
    have nonneg : 0 ≤ coefficient % (modulus : Int) := Int.emod_nonneg _ (by omega)
    have reducedBound : reduced < modulus :=
      (Int.toNat_lt nonneg).2 (Int.emod_lt_of_pos _ pos)
    constructor
    · rw [← encoded, encodeResidue_toNat, Nat.mod_eq_of_lt reducedBound]
      change (value * reduced) % modulus = 1
      apply Int.ofNat_inj.mp
      rw [Int.natCast_emod, Int.natCast_mul, Int.toNat_of_nonneg nonneg]
      rw [Int.mul_emod value (coefficient % modulus) modulus,
        Int.emod_emod, ← Int.mul_emod]
      have combination := bezout_spec value modulus
      rw [coprime] at combination
      have oneMod : (1 : Int) % modulus = 1 := Int.emod_eq_of_lt (by decide) (by
        exact_mod_cast modulus_gt_one field)
      rw [← Int.add_mul_emod_self_left (value * coefficient) (modulus : Int)
        (bezout value modulus).2, combination]
      exact oneMod
    · rw [← encoded]
      exact encodeResidue_lt field reduced
  · simp [inv, ← show value = residue field input from rfl,
      ← show modulus = field.modulus from rfl, zero, coprime] at success

end SorobanLean.Host.ScalarField
