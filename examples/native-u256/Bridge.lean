import NativeU256.Code.Funs
import SorobanLean.Host.Math
import SorobanLean.Production.Correspondence
import SorobanLean.ProofAudit

namespace NativeU256.Bridge

open Aeneas Aeneas.Std
open Code.ethnum.uint (U256)
open SorobanLean.Host

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

private abbrev radix : Nat := 340282366920938463463374607431768211456

private def pack (hi lo : U128) : U256 := Array.make 2#usize [lo, hi]

/-- Interpret the two limbs of the pinned little-endian `ethnum::U256`. -/
def decode (value : U256) : Nat :=
  (value.val[1]'(by simp [Array.property])).val * radix +
    (value.val[0]'(by simp [Array.property])).val

def observe (result : Result (Option U256)) : Result (Option Nat) := do
  let checked ← result
  .ok (checked.map decode)

private theorem decode_pack (hi lo : U128) : decode (pack hi lo) = hi.val * radix + lo.val := rfl

private theorem high_pack (hi lo : U128) : U256.high (pack hi lo) = .ok hi := rfl

private theorem low_pack (hi lo : U128) : U256.low (pack hi lo) = .ok lo := rfl

private theorem bind_ok_monad (value : α) (next : α → Result β) :
    (do let x ← Result.ok value; next x) = next value := bind_ok value next

attribute [local simp] bind_ok_monad

private theorem high_mut_pack (hi lo : U128) :
    U256.high_mut (pack hi lo) = .ok (hi, fun next => pack next lo) := by
  have get : (pack hi lo).index_usize 1#usize = .ok hi := high_pack hi lo
  have set (next : U128) : (pack hi lo).set 1#usize next = pack next lo :=
    Aeneas.Std.Array.ext _ _ rfl
  simp only [U256.high_mut, Array.index_mut_usize, get, Bind.bind, bind_ok, set, uncurry_apply_pair]

private theorem every_pair (value : U256) : ∃ hi lo, value = pack hi lo := by
  have length : value.val.length = 2 := value.property
  obtain ⟨lo, hi, limbs⟩ : ∃ lo hi, value.val = [lo, hi] := by
    cases h : value.val with
    | nil => simp [h] at length
    | cons lo rest =>
      cases rest with
      | nil => simp [h] at length
      | cons hi rest =>
        have empty : rest = [] := by simpa [h] using length
        subst rest
        exact ⟨lo, hi, rfl⟩
  exact ⟨hi, lo, Aeneas.Std.Array.ext _ _ limbs⟩

private theorem packed_bound (hi lo : U128) : decode (pack hi lo) < 2 ^ 256 := by
  rw [decode_pack]
  have hiBound := U128.lt_succ_max hi
  have loBound := U128.lt_succ_max lo
  simp only [radix] at *
  omega

private theorem add_limb (x y : U128) :
    let r := core.num.U128.overflowing_add x y
    r.1.val + r.2.toNat * radix = x.val + y.val := by
  have hx := U128.lt_succ_max x
  have hy := U128.lt_succ_max y
  simp only [core.num.U128.overflowing_add, UScalar.overflowing_add, UScalar.val,
    BitVec.toNat_add, BitVec.uaddOverflow]
  change (x.val + y.val) % radix + (decide (radix ≤ x.val + y.val)).toNat * radix = _
  change (x.val + y.val) % radix + (decide (radix ≤ x.val + y.val)).toNat * radix = x.val + y.val
  by_cases over : radix ≤ x.val + y.val <;>
    simp only [over, decide_true, decide_false, Bool.toNat_false, Bool.toNat_true, Nat.zero_mul,
      Nat.one_mul, Nat.add_zero, radix] <;> (simp only [radix] at over; omega)

private theorem sub_limb (x y : U128) :
    let r := core.num.U128.overflowing_sub x y
    r.1.val + y.val = x.val + r.2.toNat * radix := by
  have h := UScalar.overflowing_sub_eq x y
  change (if x.val < y.val then
      (core.num.U128.overflowing_sub x y).1.val + y.val = x.val + UScalar.size .U128 ∧
        (core.num.U128.overflowing_sub x y).2 = true
    else
      (core.num.U128.overflowing_sub x y).1.val = x.val - y.val ∧
        (core.num.U128.overflowing_sub x y).2 = false) at h
  dsimp only
  by_cases under : x.val < y.val
  · rw [ite_eq_left under] at h
    rw [h.2]
    simpa [Bool.toNat, U128.size, UScalar.size, UScalarTy.numBits, U128.numBits, radix] using h.1
  · rw [ite_eq_right under] at h
    rw [h.1, h.2]
    simp [Bool.toNat]
    omega

private theorem checked_add_kernel (ah al bh bl : U128) :
    let low := core.num.U128.overflowing_add al bl
    let carry := UScalar.cast_fromBool .U128 low.2
    let high0 := core.num.U128.overflowing_add ah carry
    let high := core.num.U128.overflowing_add high0.1 bh
    Code.host.num.soroban_checked_add (pack ah al) (pack bh bl) =
      .ok (if high0.2 || high.2 then none else some (pack high.1 low.1)) := by
  simp only [Code.host.num.soroban_checked_add, Code.ethnum.uint.api.U256.checked_add,
    Code.ethnum.uint.api.U256.overflowing_add, Code.ethnum.intrinsics.native.add.uaddc,
    Code.ethnum.uint.U256.from_words, low_pack, high_pack, lift, bind_ok,
    core.mem.maybe_uninit.MaybeUninit.uninit, core.mem.maybe_uninit.MaybeUninit.write]
  cases hLow : core.num.U128.overflowing_add al bl with
  | mk lo lowCarry =>
    cases hHigh0 : core.num.U128.overflowing_add ah (UScalar.cast_fromBool .U128 lowCarry) with
    | mk hi carry =>
      cases hHigh : core.num.U128.overflowing_add hi bh with
      | mk value overflow =>
        cases carry <;> cases overflow <;>
          (simp only [hHigh0, hHigh, pack, Bool.false_eq_true, ite_true, ite_false,
            Bool.or_true, Bool.or_false, core.mem.maybe_uninit.MaybeUninit.assume_init, bind_ok,
            uncurry_apply_pair])

private theorem checked_sub_kernel (ah al bh bl : U128) :
    let low := core.num.U128.overflowing_sub al bl
    let carry := UScalar.cast_fromBool .U128 low.2
    let high0 := core.num.U128.overflowing_sub ah carry
    let high := core.num.U128.overflowing_sub high0.1 bh
    Code.host.num.soroban_checked_sub (pack ah al) (pack bh bl) =
      .ok (if high0.2 || high.2 then none else some (pack high.1 low.1)) := by
  simp only [Code.host.num.soroban_checked_sub, Code.ethnum.uint.api.U256.checked_sub,
    Code.ethnum.uint.api.U256.overflowing_sub, Code.ethnum.intrinsics.native.sub.usubc,
    Code.ethnum.uint.U256.from_words, low_pack, high_pack, lift, bind_ok,
    core.mem.maybe_uninit.MaybeUninit.uninit, core.mem.maybe_uninit.MaybeUninit.write]
  cases hLow : core.num.U128.overflowing_sub al bl with
  | mk lo lowCarry =>
    cases hHigh0 : core.num.U128.overflowing_sub ah (UScalar.cast_fromBool .U128 lowCarry) with
    | mk hi carry =>
      cases hHigh : core.num.U128.overflowing_sub hi bh with
      | mk value overflow =>
        cases carry <;> cases overflow <;>
          (simp only [hHigh0, hHigh, pack, Bool.false_eq_true, ite_true, ite_false,
            Bool.or_true, Bool.or_false, core.mem.maybe_uninit.MaybeUninit.assume_init, bind_ok,
            uncurry_apply_pair])

/-- All two-limb inputs produce the exact natural sum when it fits in U256. -/
theorem checked_add_matches (a b : U256) :
    observe (Code.host.num.soroban_checked_add a b) = .ok (Math.unsignedRange (decode a + decode b)) := by
  obtain ⟨ah, al, rfl⟩ := every_pair a
  obtain ⟨bh, bl, rfl⟩ := every_pair b
  rw [checked_add_kernel]
  let low := core.num.U128.overflowing_add al bl
  let carry := UScalar.cast_fromBool .U128 low.2
  let high0 := core.num.U128.overflowing_add ah carry
  let high := core.num.U128.overflowing_add high0.1 bh
  change observe (.ok (if high0.2 || high.2 then none else some (pack high.1 low.1))) = _
  have lowLaw : low.1.val + low.2.toNat * radix = al.val + bl.val := add_limb al bl
  have high0Law : high0.1.val + high0.2.toNat * radix = ah.val + low.2.toNat := by
    simpa only [carry, UScalar.cast_fromBool_val_eq] using add_limb ah carry
  have highLaw : high.1.val + high.2.toNat * radix = high0.1.val + bh.val := add_limb high0.1 bh
  have fits := packed_bound high.1 low.1
  have exactSum : decode (pack high.1 low.1) + (high0.2.toNat + high.2.toNat) * (2 ^ 256) =
      decode (pack ah al) + decode (pack bh bl) := by
    simp only [decode_pack]
    have middle : high.1.val + (high0.2.toNat + high.2.toNat) * radix = ah.val + bh.val + low.2.toNat := by
      rw [Nat.add_mul]
      calc
        _ = (high.1.val + high.2.toNat * radix) + high0.2.toNat * radix := by ac_rfl
        _ = (high0.1.val + high0.2.toNat * radix) + bh.val := by rw [highLaw]; ac_rfl
        _ = _ := by rw [high0Law]; ac_rfl
    calc
      _ = (high.1.val + (high0.2.toNat + high.2.toNat) * radix) * radix + low.1.val := by
        have base : 2 ^ 256 = radix * radix := by decide
        rw [base]
        simp only [Nat.add_mul, Nat.mul_assoc]
        ac_rfl
      _ = (ah.val + bh.val + low.2.toNat) * radix + low.1.val := by rw [middle]
      _ = ah.val * radix + bh.val * radix + (low.1.val + low.2.toNat * radix) := by
        simp only [Nat.add_mul]
        ac_rfl
      _ = _ := by rw [lowLaw]; ac_rfl
  cases flag0 : high0.2 <;> cases flag1 : high.2 <;>
    simp only [flag0, flag1, Bool.toNat_false, Bool.toNat_true, Bool.or_true, Bool.or_false, Bool.false_eq_true, ite_false, ite_true, Nat.zero_add,
      Nat.add_zero, Nat.zero_mul, Nat.one_mul] at exactSum ⊢
  · rw [← exactSum, Math.unsignedRange, ite_eq_left fits]
    simp [observe]
  all_goals
    have out : ¬ decode (pack ah al) + decode (pack bh bl) < 2 ^ 256 := by omega
    rw [Math.unsignedRange, ite_eq_right out]
    simp [observe]

/-- All two-limb inputs produce the exact difference when no borrow leaves U256. -/
theorem checked_sub_matches (a b : U256) :
    observe (Code.host.num.soroban_checked_sub a b) = .ok
      (if decode b ≤ decode a then some (decode a - decode b) else none) := by
  obtain ⟨ah, al, rfl⟩ := every_pair a
  obtain ⟨bh, bl, rfl⟩ := every_pair b
  rw [checked_sub_kernel]
  let low := core.num.U128.overflowing_sub al bl
  let carry := UScalar.cast_fromBool .U128 low.2
  let high0 := core.num.U128.overflowing_sub ah carry
  let high := core.num.U128.overflowing_sub high0.1 bh
  change observe (.ok (if high0.2 || high.2 then none else some (pack high.1 low.1))) = _
  have lowLaw : low.1.val + bl.val = al.val + low.2.toNat * radix := sub_limb al bl
  have high0Law : high0.1.val + low.2.toNat = ah.val + high0.2.toNat * radix := by
    simpa only [carry, UScalar.cast_fromBool_val_eq] using sub_limb ah carry
  have highLaw : high.1.val + bh.val = high0.1.val + high.2.toNat * radix := sub_limb high0.1 bh
  have fits := packed_bound high.1 low.1
  have exactSub : decode (pack high.1 low.1) + decode (pack bh bl) =
      decode (pack ah al) + (high0.2.toNat + high.2.toNat) * (2 ^ 256) := by
    simp only [decode_pack]
    have middle : high.1.val + bh.val + low.2.toNat = ah.val + (high0.2.toNat + high.2.toNat) * radix := by
      simp only [radix] at *
      omega
    have pulled := congrArg (fun hi : Nat => hi * radix) middle
    simp only [Nat.add_mul, Nat.mul_assoc] at pulled
    have base : radix * radix = 2 ^ 256 := by decide
    rw [base] at pulled
    simp only [radix] at *
    omega
  cases flag0 : high0.2 <;> cases flag1 : high.2 <;>
    simp only [flag0, flag1, Bool.toNat_false, Bool.toNat_true, Bool.or_true, Bool.or_false, Bool.false_eq_true, ite_false, ite_true, Nat.zero_add,
      Nat.add_zero, Nat.zero_mul, Nat.one_mul] at exactSub ⊢
  · have ordered : decode (pack bh bl) ≤ decode (pack ah al) := by omega
    have value : decode (pack high.1 low.1) = decode (pack ah al) - decode (pack bh bl) := by omega
    simp [observe, bind_ok, ordered, value]
  all_goals
    have unordered : ¬ decode (pack bh bl) ≤ decode (pack ah al) := by omega
    simp [observe, bind_ok, unordered]

private abbrev lane : Nat := 18446744073709551616

private def limb (n : Nat) : U128 := ⟨BitVec.ofNat 128 n⟩

private theorem limb_val {n : Nat} (fits : n < radix) : (limb n).val = n := by
  exact Nat.mod_eq_of_lt fits

private theorem limb_of_val (x : U128) : limb x.val = x := by
  cases x with
  | mk bits =>
    change (⟨BitVec.ofNat 128 bits.toNat⟩ : U128) = ⟨bits⟩
    congr 1
    simp

private theorem scalar_ok (n : Nat) (fits : n < radix) : UScalar.tryMk .U128 n = .ok (limb n) := by
  have bound : UScalar.inBounds .U128 n := by
    change n < 2 ^ UScalarTy.U128.numBits
    exact fits
  have good := (UScalar.check_bounds_eq_inBounds .U128 n).mpr bound
  unfold UScalar.tryMk UScalar.tryMkOpt
  simp only [dite_eq_left good, Result.ofOption]
  congr 1
  rw [← limb_of_val (UScalar.ofNatCore n _), UScalar.ofNatCore_val_eq]

private theorem add_ok (x y : U128) (fits : x.val + y.val < radix) :
    (x + y : Result U128) = .ok (limb (x.val + y.val)) := scalar_ok _ fits

private theorem mul_ok (x y : U128) (fits : x.val * y.val < radix) :
    (x * y : Result U128) = .ok (limb (x.val * y.val)) := scalar_ok _ fits

private theorem shift_count : Code.ethnum.intrinsics.native.mul.umulddi3.BITS_IN_DWORD_2 = 64#u32 := by
  unfold Code.ethnum.intrinsics.native.mul.umulddi3.BITS_IN_DWORD_2
  rfl

private theorem mask_constant : Code.ethnum.intrinsics.native.mul.umulddi3.LOWER_MASK = .ok (limb (lane - 1)) := by
  rw [Code.ethnum.intrinsics.native.mul.umulddi3.LOWER_MASK, shift_count]
  change UScalar.shiftRight core.num.U128.MAX 64 = _
  rw [UScalar.shiftRight, ite_eq_left (by decide : 64 < UScalarTy.U128.numBits)]
  rfl

private theorem mask_low (x : U128) : (x &&& limb (lane - 1) : U128) = limb (x.val % lane) := by
  rw [← limb_of_val (x &&& limb (lane - 1) : U128)]
  congr 1
  change (x.bv &&& (limb (lane - 1)).bv).toNat = _
  rw [BitVec.toNat_and]
  change x.val &&& (limb (lane - 1)).val = _
  rw [limb_val (by decide : lane - 1 < radix)]
  exact Nat.and_two_pow_sub_one_eq_mod x.val 64

private theorem shr_lane (x : U128) : (x >>> (64#u32) : Result U128) = .ok (limb (x.val / lane)) := by
  change UScalar.shiftRight x 64 = _
  unfold UScalar.shiftRight
  rw [ite_eq_left (by decide : 64 < UScalarTy.U128.numBits)]
  congr 1
  rw [← limb_of_val (⟨x.bv.ushiftRight 64⟩ : U128)]
  congr 1
  change (x.bv >>> 64).toNat = x.val / lane
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rfl

private theorem shl_lane (x : U128) : (x <<< (64#u32) : Result U128) = .ok (limb (x.val * lane)) := by
  have shifted : x.bv.shiftLeft 64 = BitVec.ofNat 128 (x.val * lane) := by
    apply BitVec.eq_of_toNat_eq
    change (x.bv <<< 64).toNat = (BitVec.ofNat 128 (x.val * lane)).toNat
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    rfl
  change UScalar.shiftLeft x 64 = _
  rw [UScalar.shiftLeft, ite_eq_left (by decide : 64 < UScalarTy.U128.numBits), shifted]
  rfl

private theorem lane_product {a b : Nat} (ha : a < lane) (hb : b < lane) :
    a * b ≤ (lane - 1) * (lane - 1) :=
  Nat.mul_le_mul (Nat.le_sub_one_of_lt ha) (Nat.le_sub_one_of_lt hb)

private theorem lane_mod (x : Nat) : x % lane < lane := Nat.mod_lt _ (by decide)

private theorem lane_div {x : Nat} (fits : x < radix) : x / lane < lane :=
  (Nat.div_lt_iff_lt_mul (by decide : 0 < lane)).mpr fits

private theorem lane_put {lo hi : Nat} (low : lo < lane) (high : hi < lane) : lo + hi * lane < radix := by
  simp only [lane, radix] at *
  omega

/-- The exact compiler-rt-derived 64-bit schoolbook path used to multiply the
low limbs. Every internal checked u128 operation is in range. -/
private theorem umulddi3_exact (a b : U128) :
    ∃ hi lo, Code.ethnum.intrinsics.native.mul.umulddi3 a b = .ok (pack hi lo) ∧
      decode (pack hi lo) = a.val * b.val := by
  let al := a.val % lane
  let ah := a.val / lane
  let bl := b.val % lane
  let bh := b.val / lane
  let ll := al * bl
  let cross1 := ah * bl
  let cross2 := bh * al
  let hh := ah * bh
  let t1 := ll / lane + cross1
  let mid := ll % lane + t1 % lane * lane
  let t2 := t1 % lane + cross2
  let low := ll % lane + t2 % lane * lane
  let high := t1 / lane + t2 / lane + hh
  have alB : al < lane := lane_mod a.val
  have ahB : ah < lane := lane_div (U128.lt_succ_max a)
  have blB : bl < lane := lane_mod b.val
  have bhB : bh < lane := lane_div (U128.lt_succ_max b)
  have llB : ll ≤ (lane - 1) * (lane - 1) := lane_product alB blB
  have cross1B : cross1 ≤ (lane - 1) * (lane - 1) := lane_product ahB blB
  have cross2B : cross2 ≤ (lane - 1) * (lane - 1) := lane_product bhB alB
  have hhB : hh ≤ (lane - 1) * (lane - 1) := lane_product ahB bhB
  have llR : ll < radix := by simp only [lane, radix] at *; omega
  have cross1R : cross1 < radix := by simp only [lane, radix] at *; omega
  have cross2R : cross2 < radix := by simp only [lane, radix] at *; omega
  have hhR : hh < radix := by simp only [lane, radix] at *; omega
  have t1R : t1 < radix := by
    have bound := lane_div llR
    change ll / lane + cross1 < radix
    simp only [lane, radix] at *
    omega
  have t2R : t2 < radix := by
    have bound := lane_mod t1
    change t1 % lane + cross2 < radix
    simp only [lane, radix] at *
    omega
  have high1R : t1 / lane + t2 / lane < radix := by
    have bound1 := lane_div t1R
    have bound2 := lane_div t2R
    simp only [lane, radix] at *
    omega
  have highR : high < radix := by
    have bound1 := lane_div t1R
    have bound2 := lane_div t2R
    change t1 / lane + t2 / lane + hh < radix
    simp only [lane, radix] at *
    omega
  have midR : mid < radix := lane_put (lane_mod ll) (lane_mod t1)
  have lowR : low < radix := lane_put (lane_mod ll) (lane_mod t2)
  have midDiv : mid / lane = t1 % lane := by
    change (ll % lane + t1 % lane * lane) / lane = t1 % lane
    simp only [lane]
    omega
  have midMod : mid % lane = ll % lane := by
    change (ll % lane + t1 % lane * lane) % lane = ll % lane
    simp only [lane]
    omega
  refine ⟨limb high, limb low, ?_, ?_⟩
  · have maskAL : (a &&& limb (lane - 1) : U128) = limb al := mask_low a
    have maskBL : (b &&& limb (lane - 1) : U128) = limb bl := mask_low b
    have shrA : (a >>> (64#u32) : Result U128) = .ok (limb ah) := shr_lane a
    have shrB : (b >>> (64#u32) : Result U128) = .ok (limb bh) := shr_lane b
    have alR : al < radix := by simp only [lane, radix] at *; omega
    have ahR : ah < radix := by simp only [lane, radix] at *; omega
    have blR : bl < radix := by simp only [lane, radix] at *; omega
    have bhR : bh < radix := by simp only [lane, radix] at *; omega
    have small (x : Nat) : x < lane → x < radix := by simp only [lane, radix]; omega
    have llDo : (limb al * limb bl : Result U128) = .ok (limb ll) := by
      simpa only [limb_val alR, limb_val blR] using mul_ok (limb al) (limb bl)
        (by simpa only [limb_val alR, limb_val blR] using llR)
    have cross1Do : (limb ah * limb bl : Result U128) = .ok (limb cross1) := by
      simpa only [limb_val ahR, limb_val blR] using mul_ok (limb ah) (limb bl)
        (by simpa only [limb_val ahR, limb_val blR] using cross1R)
    have cross2Do : (limb bh * limb al : Result U128) = .ok (limb cross2) := by
      simpa only [limb_val bhR, limb_val alR] using mul_ok (limb bh) (limb al)
        (by simpa only [limb_val bhR, limb_val alR] using cross2R)
    have hhDo : (limb ah * limb bh : Result U128) = .ok (limb hh) := by
      simpa only [limb_val ahR, limb_val bhR] using mul_ok (limb ah) (limb bh)
        (by simpa only [limb_val ahR, limb_val bhR] using hhR)
    have doAdd (x y : Nat) (hx : x < radix) (hy : y < radix) (h : x + y < radix) :
        (limb x + limb y : Result U128) = .ok (limb (x + y)) := by
      simpa only [limb_val hx, limb_val hy] using add_ok (limb x) (limb y)
        (by simpa only [limb_val hx, limb_val hy] using h)
    have t1Do : (limb (ll / lane) + limb cross1 : Result U128) = .ok (limb t1) :=
      doAdd _ _ (small _ (lane_div llR)) cross1R t1R
    have midShiftR : t1 % lane * lane < radix :=
      Nat.mul_lt_mul_of_pos_right (lane_mod t1) (by decide : 0 < lane)
    have midDo : (limb (ll % lane) + limb (t1 % lane * lane) : Result U128) = .ok (limb mid) :=
      doAdd _ _ (small _ (lane_mod ll)) midShiftR midR
    have t2Do : (limb (t1 % lane) + limb cross2 : Result U128) = .ok (limb t2) :=
      doAdd _ _ (small _ (lane_mod t1)) cross2R t2R
    have lowShiftR : t2 % lane * lane < radix :=
      Nat.mul_lt_mul_of_pos_right (lane_mod t2) (by decide : 0 < lane)
    have lowDo : (limb (ll % lane) + limb (t2 % lane * lane) : Result U128) = .ok (limb low) :=
      doAdd _ _ (small _ (lane_mod ll)) lowShiftR lowR
    have highDo : (limb (t1 / lane + t2 / lane) + limb hh : Result U128) = .ok (limb high) :=
      doAdd _ _ high1R hhR highR
    have high1Do : (limb (t1 / lane) + limb (t2 / lane) : Result U128) = .ok (limb (t1 / lane + t2 / lane)) :=
      doAdd _ _ (small _ (lane_div t1R)) (small _ (lane_div t2R)) high1R
    simp only [Code.ethnum.intrinsics.native.mul.umulddi3, shift_count, mask_constant,
      Shared0U128.Insts.CoreOpsBitBitAndU128U128.bitand, Shared0U128.Insts.CoreOpsBitShrU32U128.shr,
      bind_ok, lift, maskAL, maskBL, shrA, shrB, llDo, shr_lane, mask_low, shl_lane,
      limb_val llR, cross1Do, t1Do, limb_val t1R, limb_val (small _ (lane_mod t1)),
      midDo, limb_val midR, midDiv, midMod, cross2Do, t2Do, limb_val t2R,
      limb_val (small _ (lane_mod t2)), lowDo, high1Do, hhDo, highDo, U256.from_words, pack]
  · rw [decode_pack, limb_val highR, limb_val lowR]
    have aSplit : ah * lane + al = a.val := by simpa only [Nat.mul_comm] using Nat.div_add_mod (a.val) lane
    have bSplit : bh * lane + bl = b.val := by simpa only [Nat.mul_comm] using Nat.div_add_mod (b.val) lane
    have llSplit : ll / lane * lane + ll % lane = ll := by
      simpa only [Nat.mul_comm] using Nat.div_add_mod (ll) lane
    have t1Split : t1 / lane * lane + t1 % lane = t1 := by
      simpa only [Nat.mul_comm] using Nat.div_add_mod (t1) lane
    have t2Split : t2 / lane * lane + t2 % lane = t2 := by
      simpa only [Nat.mul_comm] using Nat.div_add_mod (t2) lane
    have base : radix = lane * lane := by decide
    rw [base]
    calc
      high * (lane * lane) + low =
          ((t1 / lane * lane) + (t2 / lane * lane + t2 % lane) + hh * lane) * lane + ll % lane := by
            dsimp only [high, low]
            ring
      _ = (t1 / lane * lane + t2 + hh * lane) * lane + ll % lane := by rw [t2Split]
      _ = (t1 + cross2 + hh * lane) * lane + ll % lane := by
        dsimp only [t2]
        rw [← Nat.add_assoc (t1 / lane * lane), t1Split]
      _ = (ll / lane * lane + ll % lane) + (cross1 + cross2 + hh * lane) * lane := by
        dsimp only [t1]
        ring
      _ = ll + (cross1 + cross2 + hh * lane) * lane := by rw [llSplit]
      _ = a.val * b.val := by
        rw [← aSplit, ← bSplit]
        dsimp only [ll, cross1, cross2, hh]
        ring

private theorem checked_mul_kernel (ah al bh bl initialHigh initialLow : U128)
    (lowProduct : Code.ethnum.intrinsics.native.mul.umulddi3 al bl = .ok (pack initialHigh initialLow)) :
    let cross1 := core.num.U128.overflowing_mul ah bl
    let cross2 := core.num.U128.overflowing_mul al bh
    let middle := core.num.U128.overflowing_add cross1.1 cross2.1
    let high := core.num.U128.overflowing_add initialHigh middle.1
    let overflow := (((cross1.2 || cross2.2) || middle.2) || high.2) || ((ah != 0#u128) && (bh != 0#u128))
    Code.host.num.soroban_checked_mul (pack ah al) (pack bh bl) =
      .ok (if overflow then none else some (pack high.1 initialLow)) := by
  simp only [Code.host.num.soroban_checked_mul, Code.ethnum.uint.api.U256.checked_mul,
    Code.ethnum.uint.api.U256.overflowing_mul, Code.ethnum.intrinsics.native.mul.umulc,
    low_pack, high_pack, high_mut_pack, lowProduct, lift, bind_ok_monad, uncurry_apply_pair,
    core.mem.maybe_uninit.MaybeUninit.uninit, core.mem.maybe_uninit.MaybeUninit.write]
  cases x : core.num.U128.overflowing_mul ah bl with
  | mk xValue xOverflow =>
    cases y : core.num.U128.overflowing_mul al bh with
    | mk yValue yOverflow =>
      cases z : core.num.U128.overflowing_add xValue yValue with
      | mk zValue zOverflow =>
        cases h : core.num.U128.overflowing_add initialHigh zValue with
        | mk hValue hOverflow =>
          simp only [z, h, bind_ok, uncurry_apply_pair, core.mem.maybe_uninit.MaybeUninit.assume_init]
          split <;> rfl

private theorem mul_flag (x y : U128) :
    (core.num.U128.overflowing_mul x y).2 = false ↔ x.val * y.val < radix := by
  change decide (radix ≤ x.val * y.val) = false ↔ x.val * y.val < radix
  simp

private theorem add_flag (x y : U128) :
    (core.num.U128.overflowing_add x y).2 = false ↔ x.val + y.val < radix := by
  change decide (radix ≤ x.val + y.val) = false ↔ x.val + y.val < radix
  simp

private theorem mul_value (x y : U128) (fits : x.val * y.val < radix) :
    (core.num.U128.overflowing_mul x y).1.val = x.val * y.val :=
  Nat.mod_eq_of_lt fits

private theorem add_value (x y : U128) (fits : x.val + y.val < radix) :
    (core.num.U128.overflowing_add x y).1.val = x.val + y.val :=
  Nat.mod_eq_of_lt fits

private theorem native_zero (x : U128) : x = 0#u128 ↔ x.val = 0 := by
  constructor
  · rintro rfl
    rfl
  · intro zero
    rw [← limb_of_val x, zero]
    rfl

private theorem both_nonzero (x y : U128) :
    ((x != 0#u128) && (y != 0#u128)) = false ↔ x.val * y.val = 0 := by
  by_cases zero : x.val = 0 <;> simp [native_zero, zero]

private theorem fits_product_parts (ah al bh bl ph pl : U128)
    (lowProduct : decode (pack ph pl) = al.val * bl.val) :
    let middle := ah.val * bl.val + al.val * bh.val + ph.val
    let product := decode (pack ah al) * decode (pack bh bl)
    product = ah.val * bh.val * (radix * radix) + middle * radix + pl.val ∧
      (product < 2 ^ 256 ↔ ah.val * bh.val = 0 ∧ middle < radix) := by
  dsimp only
  let middle := ah.val * bl.val + al.val * bh.val + ph.val
  have expanded : decode (pack ah al) * decode (pack bh bl) =
      ah.val * bh.val * (radix * radix) + middle * radix + pl.val := by
    simp only [decode_pack] at lowProduct ⊢
    calc
      _ = ah.val * bh.val * (radix * radix) + (ah.val * bl.val + al.val * bh.val) * radix + al.val * bl.val := by ring
      _ = _ := by rw [← lowProduct]; dsimp only [middle]; ring
  refine ⟨expanded, ?_⟩
  change decode (pack ah al) * decode (pack bh bl) < 2 ^ 256 ↔ ah.val * bh.val = 0 ∧ middle < radix
  rw [expanded]
  have base : 2 ^ 256 = radix * radix := by decide
  rw [base]
  constructor
  · intro fits
    refine ⟨?_, ?_⟩
    · by_contra nonzero
      have one : 1 ≤ ah.val * bh.val := by omega
      have bound := Nat.mul_le_mul_right (radix * radix) one
      simp only [Nat.one_mul] at bound
      omega
    · by_contra exceeds
      have bound := Nat.mul_le_mul_right radix (show radix ≤ middle from Nat.le_of_not_gt exceeds)
      omega
  · rintro ⟨zero, middleFits⟩
    rw [zero, Nat.zero_mul, Nat.zero_add]
    have lowFits := U128.lt_succ_max pl
    simp only [radix] at *
    omega

/-- The extracted multiplication produces the exact product below 2^256 and
reports overflow for every larger product. -/
theorem checked_mul_matches (a b : U256) :
    observe (Code.host.num.soroban_checked_mul a b) = .ok (Math.unsignedRange (decode a * decode b)) := by
  obtain ⟨ah, al, rfl⟩ := every_pair a
  obtain ⟨bh, bl, rfl⟩ := every_pair b
  obtain ⟨ph, pl, kernel, lowProduct⟩ := umulddi3_exact al bl
  rw [checked_mul_kernel ah al bh bl ph pl kernel]
  let cross1 := core.num.U128.overflowing_mul ah bl
  let cross2 := core.num.U128.overflowing_mul al bh
  let middle := core.num.U128.overflowing_add cross1.1 cross2.1
  let high := core.num.U128.overflowing_add ph middle.1
  let overflow := (((cross1.2 || cross2.2) || middle.2) || high.2) || ((ah != 0#u128) && (bh != 0#u128))
  let band := ah.val * bl.val + al.val * bh.val + ph.val
  let product := decode (pack ah al) * decode (pack bh bl)
  change observe (.ok (if overflow then none else some (pack high.1 pl))) = .ok (Math.unsignedRange product)
  have ⟨expanded, fitParts⟩ := fits_product_parts ah al bh bl ph pl lowProduct
  change product = ah.val * bh.val * (radix * radix) + band * radix + pl.val at expanded
  change product < 2 ^ 256 ↔ ah.val * bh.val = 0 ∧ band < radix at fitParts
  have flagLaw : overflow = false ↔ ah.val * bh.val = 0 ∧ band < radix := by
    simp only [overflow, Bool.or_eq_false_iff, both_nonzero]
    constructor
    · rintro ⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, zero⟩
      have b1 := (mul_flag ah bl).mp f1
      have b2 := (mul_flag al bh).mp f2
      have v1 : cross1.1.val = ah.val * bl.val := mul_value ah bl b1
      have v2 : cross2.1.val = al.val * bh.val := mul_value al bh b2
      have b3 := (add_flag cross1.1 cross2.1).mp f3
      have v3 : middle.1.val = cross1.1.val + cross2.1.val := add_value _ _ b3
      have b4 := (add_flag ph middle.1).mp f4
      rw [v3, v1, v2, Nat.add_comm] at b4
      exact ⟨zero, b4⟩
    · rintro ⟨zero, fits⟩
      have b1 : ah.val * bl.val < radix := by dsimp only [band] at fits; omega
      have b2 : al.val * bh.val < radix := by dsimp only [band] at fits; omega
      have v1 : cross1.1.val = ah.val * bl.val := mul_value ah bl b1
      have v2 : cross2.1.val = al.val * bh.val := mul_value al bh b2
      have b3 : cross1.1.val + cross2.1.val < radix := by rw [v1, v2]; dsimp only [band] at fits; omega
      have v3 : middle.1.val = cross1.1.val + cross2.1.val := add_value _ _ b3
      have b4 : ph.val + middle.1.val < radix := by rw [v3, v1, v2, Nat.add_comm]; exact fits
      exact ⟨⟨⟨⟨(mul_flag ah bl).mpr b1, (mul_flag al bh).mpr b2⟩,
        (add_flag cross1.1 cross2.1).mpr b3⟩, (add_flag ph middle.1).mpr b4⟩, zero⟩
  cases flag : overflow with
  | false =>
    have ⟨zero, fits⟩ := flagLaw.mp flag
    have b1 : ah.val * bl.val < radix := by dsimp only [band] at fits; omega
    have b2 : al.val * bh.val < radix := by dsimp only [band] at fits; omega
    have v1 : cross1.1.val = ah.val * bl.val := mul_value ah bl b1
    have v2 : cross2.1.val = al.val * bh.val := mul_value al bh b2
    have b3 : cross1.1.val + cross2.1.val < radix := by rw [v1, v2]; dsimp only [band] at fits; omega
    have v3 : middle.1.val = cross1.1.val + cross2.1.val := add_value _ _ b3
    have b4 : ph.val + middle.1.val < radix := by rw [v3, v1, v2, Nat.add_comm]; exact fits
    have v4 : high.1.val = band := by
      dsimp only [high]
      rw [add_value _ _ b4, v3, v1, v2, Nat.add_comm]
    have decoded : decode (pack high.1 pl) = product := by
      rw [decode_pack, v4, expanded, zero, Nat.zero_mul, Nat.zero_add]
    simp only [Bool.false_eq_true, ite_false, observe, bind_ok_monad, Option.map_some, decoded, Math.unsignedRange]
    rw [ite_eq_left (fitParts.mpr ⟨zero, fits⟩)]
  | true =>
    have exceeds : ¬ product < 2 ^ 256 := fun fits => by
      have contradiction := flagLaw.mpr (fitParts.mp fits)
      rw [flag] at contradiction
      contradiction
    simp only [ite_true, observe, bind_ok_monad, Option.map_none, Math.unsignedRange]
    rw [ite_eq_right exceeds]

/-- Read the native representation as the Soroban mathematical word. -/
def word (value : U256) : Math.Word := BitVec.ofNat 256 (decode value)

@[simp] theorem word_toNat (value : U256) : (word value).toNat = decode value := by
  obtain ⟨hi, lo, rfl⟩ := every_pair value
  rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (packed_bound hi lo)]

theorem checked_add_model (a b : U256) :
    observe (Code.host.num.soroban_checked_add a b) =
      .ok ((Math.u256_checked_add (word a) (word b)).map BitVec.toNat) := by
  rw [checked_add_matches, Math.u256_checked_add_spec, word_toNat, word_toNat]

theorem checked_sub_model (a b : U256) :
    observe (Code.host.num.soroban_checked_sub a b) =
      .ok ((Math.u256_checked_sub (word a) (word b)).map BitVec.toNat) := by
  rw [checked_sub_matches, Math.u256_checked_sub_spec, word_toNat, word_toNat]

theorem checked_mul_model (a b : U256) :
    observe (Code.host.num.soroban_checked_mul a b) =
      .ok ((Math.u256_checked_mul (word a) (word b)).map BitVec.toNat) := by
  rw [checked_mul_matches, Math.u256_checked_mul_spec, word_toNat, word_toNat]

/-- Release pin of the extracted source. The target is the ethnum kernel, not a
host import: `soroban_checked_mul` does not charge budget, decode `U256Val`s,
or encode `Void`. -/
def kernelRelease : SorobanLean.Production.Release :=
  ⟨30, "6e6c4a87f46c7fdab0c2e2be82901b1e32378223", "0.31.1-soroban.29.0.0", "0.116.1"⟩

/-- `some` is the in-range product and `none` is overflow. -/
def runCheckedMul (input : U256 × U256) (_state : Unit) : Result (Option Nat) × Unit :=
  (observe (Code.host.num.soroban_checked_mul input.1 input.2), ())

def modelCheckedMul (input : U256 × U256) (_state : Unit) : Result (Option Nat) × Unit :=
  (.ok ((Math.u256_checked_mul (word input.1) (word input.2)).map BitVec.toNat), ())

def checkedMulKernel : SorobanLean.Production.Binding kernelRelease "kernel:ethnum_u256_checked_mul" :=
  .functional _ _ id runCheckedMul modelCheckedMul

/-- The extracted `soroban_checked_mul` agrees with `Host.Math` on every pair,
including overflow. This is not `host:u256_checked_mul`. -/
theorem checked_mul_corresponds : SorobanLean.Production.Corresponds checkedMulKernel := by
  refine (SorobanLean.Production.functional_corresponds_iff _ _ id runCheckedMul modelCheckedMul).2
    ⟨⟨(pack (0#u128) (0#u128), pack (0#u128) (0#u128)), ()⟩, ?_⟩
  intro input state
  cases state
  cases input with
  | mk lhs rhs =>
    simpa [runCheckedMul, modelCheckedMul] using (checked_mul_model lhs rhs).symm

end NativeU256.Bridge

#audit_soroban_theorem NativeU256.Bridge.checked_add_matches
#audit_soroban_theorem NativeU256.Bridge.checked_sub_matches
#audit_soroban_theorem NativeU256.Bridge.checked_mul_matches
#audit_soroban_theorem NativeU256.Bridge.checked_add_model
#audit_soroban_theorem NativeU256.Bridge.checked_sub_model
#audit_soroban_theorem NativeU256.Bridge.checked_mul_model
#audit_soroban_theorem NativeU256.Bridge.checked_mul_corresponds
