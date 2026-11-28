import Std

namespace SorobanLean.Wasm.Integer

/-!
Executable operand semantics for integer numerics admitted by Soroban's Wasm profile.
The VM instantiates the width-polymorphic definitions only at 32 and 64 bits. Comparison results
are always i32. Binary arguments are in Wasm operand order, with the left operand below the right
operand on the stack. Instruction decoding, stack typing, and metering are separate.
-/

inductive Trap where
  | integerDivisionByZero
  | integerOverflow
  deriving DecidableEq, Repr

inductive BinOp where
  | add | sub | mul
  | divU | divS | remU | remS
  | and | or | xor
  | shl | shrU | shrS | rotl | rotr
  deriving DecidableEq, Repr

inductive RelOp where
  | eq | ne
  | ltU | ltS | leU | leS
  | gtU | gtS | geU | geS
  deriving DecidableEq, Repr

inductive UnOp where
  | clz | ctz | popcnt
  deriving DecidableEq, Repr

def shiftAmount (rhs : BitVec w) : Nat :=
  rhs.toNat % w

def evalBin (op : BinOp) (lhs rhs : BitVec w) : Except Trap (BitVec w) :=
  match op with
  | .add => .ok (lhs + rhs)
  | .sub => .ok (lhs - rhs)
  | .mul => .ok (lhs * rhs)
  | .divU =>
      if rhs = 0 then .error .integerDivisionByZero else .ok (lhs / rhs)
  | .divS =>
      if rhs = 0 then .error .integerDivisionByZero
      else if lhs = BitVec.intMin w ∧ rhs = -1 then .error .integerOverflow
      else .ok (lhs.sdiv rhs)
  | .remU =>
      if rhs = 0 then .error .integerDivisionByZero else .ok (lhs % rhs)
  | .remS =>
      if rhs = 0 then .error .integerDivisionByZero else .ok (lhs.srem rhs)
  | .and => .ok (lhs &&& rhs)
  | .or => .ok (lhs ||| rhs)
  | .xor => .ok (lhs ^^^ rhs)
  | .shl => .ok (lhs <<< shiftAmount rhs)
  | .shrU => .ok (lhs >>> shiftAmount rhs)
  | .shrS => .ok (lhs.sshiftRight (shiftAmount rhs))
  | .rotl => .ok (lhs.rotateLeft rhs.toNat)
  | .rotr => .ok (lhs.rotateRight rhs.toNat)

def evalRel (op : RelOp) (lhs rhs : BitVec w) : BitVec 32 :=
  (BitVec.ofBool (match op with
  | .eq => lhs == rhs
  | .ne => lhs != rhs
  | .ltU => lhs.ult rhs
  | .ltS => lhs.slt rhs
  | .leU => lhs.ule rhs
  | .leS => lhs.sle rhs
  | .gtU => rhs.ult lhs
  | .gtS => rhs.slt lhs
  | .geU => rhs.ule lhs
  | .geS => rhs.sle lhs)).setWidth 32

def evalEqz (x : BitVec w) : BitVec 32 :=
  (BitVec.ofBool (x == 0)).setWidth 32

def evalUn (op : UnOp) (x : BitVec w) : BitVec w :=
  match op with
  | .clz => x.clz
  | .ctz => x.ctz
  | .popcnt => x.cpop

def evalConst (w : Nat) (immediate : Int) : BitVec w :=
  BitVec.ofInt w immediate

def wrapI64 (x : BitVec 64) : BitVec 32 :=
  x.setWidth 32

def extendI32U (x : BitVec 32) : BitVec 64 :=
  x.setWidth 64

def extendI32S (x : BitVec 32) : BitVec 64 :=
  x.signExtend 64

def signExtendLow (lowWidth : Nat) (x : BitVec w) : BitVec w :=
  (x.setWidth lowWidth).signExtend w

theorem add_spec (lhs rhs : BitVec w) :
    (evalBin .add lhs rhs).map BitVec.toNat = .ok ((lhs.toNat + rhs.toNat) % 2^w) :=
  congrArg Except.ok (BitVec.toNat_add lhs rhs)

theorem sub_spec (lhs rhs : BitVec w) :
    (evalBin .sub lhs rhs).map BitVec.toNat = .ok ((lhs.toNat + (2^w - rhs.toNat)) % 2^w) :=
  congrArg Except.ok (BitVec.toNat_sub' lhs rhs)

theorem mul_spec (lhs rhs : BitVec w) :
    (evalBin .mul lhs rhs).map BitVec.toNat = .ok ((lhs.toNat * rhs.toNat) % 2^w) :=
  congrArg Except.ok (BitVec.toNat_mul lhs rhs)

private theorem toNat_eq_zero (x : BitVec w) : x.toNat = 0 ↔ x = 0 := by
  simpa using (BitVec.toNat_eq (x := x) (y := (0 : BitVec w))).symm

private theorem toInt_eq_zero (x : BitVec w) : x.toInt = 0 ↔ x = 0 := by
  constructor
  · intro h
    exact BitVec.eq_of_toInt_eq (by simpa using h)
  · intro h
    simp [h]

theorem divU_spec (lhs rhs : BitVec w) :
    (evalBin .divU lhs rhs).map BitVec.toNat =
      if rhs.toNat = 0 then .error .integerDivisionByZero else .ok (lhs.toNat / rhs.toNat) := by
  simp only [evalBin, toNat_eq_zero]
  split
  · rfl
  · exact congrArg Except.ok BitVec.toNat_udiv

theorem remU_spec (lhs rhs : BitVec w) :
    (evalBin .remU lhs rhs).map BitVec.toNat =
      if rhs.toNat = 0 then .error .integerDivisionByZero else .ok (lhs.toNat % rhs.toNat) := by
  simp only [evalBin, toNat_eq_zero]
  split
  · rfl
  · exact congrArg Except.ok BitVec.toNat_umod

theorem divS_spec (lhs rhs : BitVec w) (hw : 0 < w) :
    (evalBin .divS lhs rhs).map BitVec.toInt =
      if rhs.toInt = 0 then .error .integerDivisionByZero
      else if lhs.toInt = -(2^(w - 1)) ∧ rhs.toInt = -1 then .error .integerOverflow
      else .ok (lhs.toInt.tdiv rhs.toInt) := by
  have hmin : lhs.toInt = -(2^(w - 1)) ↔ lhs = BitVec.intMin w := by
    rw [← BitVec.toInt_intMin_of_pos hw]
    exact ⟨BitVec.eq_of_toInt_eq, congrArg BitVec.toInt⟩
  have hneg : rhs.toInt = -1 ↔ rhs = -1 := by
    have h : (-1 : BitVec w).toInt = -1 := by
      have halt : (-1 : BitVec w) = BitVec.allOnes w := BitVec.neg_one_eq_allOnes
      rw [halt, BitVec.toInt_allOnes, ite_eq_left hw]
    rw [← h]
    exact ⟨BitVec.eq_of_toInt_eq, congrArg BitVec.toInt⟩
  simp only [evalBin, toInt_eq_zero, hmin, hneg]
  split
  · rfl
  · split
    · rfl
    · rename_i hover
      apply congrArg Except.ok
      apply BitVec.toInt_sdiv_of_ne_or_ne
      by_cases heq : lhs = BitVec.intMin w
      · exact Or.inr (fun h => hover ⟨heq, h⟩)
      · exact Or.inl heq

theorem remS_spec (lhs rhs : BitVec w) :
    (evalBin .remS lhs rhs).map BitVec.toInt =
      if rhs.toInt = 0 then .error .integerDivisionByZero else .ok (lhs.toInt.tmod rhs.toInt) := by
  simp only [evalBin, toInt_eq_zero]
  split
  · rfl
  · exact congrArg Except.ok (BitVec.toInt_srem lhs rhs)

theorem and_spec (lhs rhs : BitVec w) :
    (evalBin .and lhs rhs).map BitVec.toNat = .ok (lhs.toNat &&& rhs.toNat) :=
  congrArg Except.ok (BitVec.toNat_and lhs rhs)

theorem or_spec (lhs rhs : BitVec w) :
    (evalBin .or lhs rhs).map BitVec.toNat = .ok (lhs.toNat ||| rhs.toNat) :=
  congrArg Except.ok (BitVec.toNat_or lhs rhs)

theorem xor_spec (lhs rhs : BitVec w) :
    (evalBin .xor lhs rhs).map BitVec.toNat = .ok (lhs.toNat ^^^ rhs.toNat) :=
  congrArg Except.ok (BitVec.toNat_xor lhs rhs)

theorem shl_spec (lhs rhs : BitVec w) :
    (evalBin .shl lhs rhs).map BitVec.toNat = .ok ((lhs.toNat * 2^(rhs.toNat % w)) % 2^w) := by
  simp [evalBin, Except.map, shiftAmount, Nat.shiftLeft_eq]

theorem shrU_spec (lhs rhs : BitVec w) :
    (evalBin .shrU lhs rhs).map BitVec.toNat = .ok (lhs.toNat / 2^(rhs.toNat % w)) := by
  simp [evalBin, Except.map, shiftAmount, Nat.shiftRight_eq_div_pow]

theorem shrS_spec (lhs rhs : BitVec w) :
    (evalBin .shrS lhs rhs).map BitVec.toInt = .ok (lhs.toInt / 2^(rhs.toNat % w)) := by
  simp [evalBin, Except.map, shiftAmount, Int.shiftRight_eq_div_pow]

theorem rotl_spec (lhs rhs : BitVec w) :
    (evalBin .rotl lhs rhs).map BitVec.toNat =
      .ok ((lhs.toNat * 2^(rhs.toNat % w) + lhs.toNat / 2^(w - rhs.toNat % w)) % 2^w) :=
  congrArg Except.ok (BitVec.toNat_rotateLeft_eq_add lhs rhs.toNat)

theorem rotr_spec (lhs rhs : BitVec w) :
    (evalBin .rotr lhs rhs).map BitVec.toNat =
      .ok ((lhs.toNat / 2^(rhs.toNat % w) + lhs.toNat * 2^(w - rhs.toNat % w)) % 2^w) :=
  congrArg Except.ok (BitVec.toNat_rotateRight_eq_add lhs rhs.toNat)

theorem rel_spec (op : RelOp) (lhs rhs : BitVec w) :
    (evalRel op lhs rhs).toNat =
      if (match op with
      | .eq => decide (lhs.toNat = rhs.toNat)
      | .ne => decide (lhs.toNat ≠ rhs.toNat)
      | .ltU => decide (lhs.toNat < rhs.toNat)
      | .ltS => decide (lhs.toInt < rhs.toInt)
      | .leU => decide (lhs.toNat ≤ rhs.toNat)
      | .leS => decide (lhs.toInt ≤ rhs.toInt)
      | .gtU => decide (lhs.toNat > rhs.toNat)
      | .gtS => decide (lhs.toInt > rhs.toInt)
      | .geU => decide (lhs.toNat ≥ rhs.toNat)
      | .geS => decide (lhs.toInt ≥ rhs.toInt)) then 1 else 0 := by
  cases op <;>
    simp [evalRel, BitVec.toNat_setWidth_of_le (by decide : 1 ≤ 32),
      BitVec.ult, BitVec.ule, BitVec.slt, BitVec.sle, BitVec.toNat_eq, Bool.toNat, Bool.cond_eq_ite]

theorem eqz_spec (x : BitVec w) :
    (evalEqz x).toNat = if x.toNat = 0 then 1 else 0 := by
  simp [evalEqz, BitVec.toNat_setWidth_of_le (by decide : 1 ≤ 32),
    toNat_eq_zero, Bool.toNat, Bool.cond_eq_ite]

theorem clz_zero_spec :
    (evalUn .clz (0 : BitVec w)).toNat = w := by
  have h : (0 : BitVec w).clz = BitVec.ofNat w w := BitVec.clz_eq_iff_eq_zero.mpr rfl
  simpa [evalUn, Nat.mod_eq_of_lt (Nat.lt_two_pow_self (n := w))] using congrArg BitVec.toNat h

theorem clz_nonzero_spec (x : BitVec w) (hw : 0 < w) (hx : x ≠ 0) :
    let n := (evalUn .clz x).toNat
    n < w ∧ 2^(w - 1 - n) ≤ x.toNat ∧ x.toNat < 2^(w - n) :=
  ⟨by simpa [evalUn, BitVec.lt_def, Nat.mod_eq_of_lt (Nat.lt_two_pow_self (n := w))]
        using BitVec.clz_lt_iff_ne_zero.mpr hx,
    BitVec.two_pow_sub_clz_le_toNat_of_ne_zero hw hx, BitVec.toNat_lt_two_pow_sub_clz⟩

theorem ctz_zero_spec :
    (evalUn .ctz (0 : BitVec w)).toNat = w := by
  have h : (0 : BitVec w).reverse = 0 := BitVec.reverse_eq_zero_iff.mpr rfl
  rw [evalUn, BitVec.ctz, h]
  exact clz_zero_spec

theorem ctz_nonzero_spec (x : BitVec w) (hx : x ≠ 0) :
    let n := (evalUn .ctz x).toNat
    n < w ∧ x.getLsbD n = true ∧ ∀ i, i < n → x.getLsbD i = false :=
  ⟨by simpa [evalUn, BitVec.lt_def, Nat.mod_eq_of_lt (Nat.lt_two_pow_self (n := w))]
        using BitVec.ctz_lt_iff_ne_zero.mpr hx,
    BitVec.getLsbD_true_ctz_of_ne_zero hx, fun _ hi => BitVec.getLsbD_false_of_lt_ctz hi⟩

private theorem countOnes (x : BitVec w) (n acc : Nat) :
    x.cpopNatRec n acc = acc + ((List.range n).map x.getLsbD).count true := by
  induction n generalizing acc with
  | zero => simp [BitVec.cpopNatRec]
  | succ n ih =>
      rw [BitVec.cpopNatRec, ih, List.range_succ]
      cases h : x.getLsbD n <;> simp [h, Nat.add_comm, Nat.add_left_comm]

theorem popcnt_spec (x : BitVec w) :
    (evalUn .popcnt x).toNat = ((List.range w).map x.getLsbD).count true := by
  simp only [evalUn, BitVec.toNat_cpop, countOnes, Nat.zero_add]

theorem const_spec (w : Nat) (immediate : Int) (hw : 0 < w)
    (lower : -(2^(w - 1)) ≤ immediate) (upper : immediate < 2^(w - 1)) :
    (evalConst w immediate).toInt = immediate :=
  BitVec.toInt_ofInt_eq_self hw lower upper

theorem wrapI64_spec (x : BitVec 64) :
    (wrapI64 x).toNat = x.toNat % 2^32 :=
  BitVec.toNat_setWidth 32 x

theorem extendI32U_spec (x : BitVec 32) :
    (extendI32U x).toNat = x.toNat :=
  BitVec.toNat_setWidth_of_le (by decide)

theorem extendI32S_spec (x : BitVec 32) :
    (extendI32S x).toInt = x.toInt :=
  BitVec.toInt_signExtend_of_le (by decide)

theorem signExtendLow_spec (x : BitVec w) (h : lowWidth ≤ w) :
    (signExtendLow lowWidth x).toInt = (x.toNat : Int).bmod (2^lowWidth) := by
  rw [signExtendLow, BitVec.toInt_signExtend_of_le h, ← BitVec.signExtend_eq_setWidth_of_le x h]
  exact BitVec.toInt_signExtend_eq_toNat_bmod_of_le h

end SorobanLean.Wasm.Integer
