import ExactFee

open Aeneas Aeneas.Std Result

namespace FeeWords

abbrev Word := BitVec 64

def tag (n : Word) : Word := (n <<< 32) ||| 4
def encode (x : Std.U32) : Word := tag (x.bv.setWidth 64)

/-- Byte slice [0x90, 0xc1) from the pinned split function. -/
def body : List Nat :=
  [ 0x20, 0x02, 0x20, 0x01, 0x42, 0x20, 0x88, 0x22, 0x01, 0x20, 0x00, 0x42,
    0x20, 0x88, 0x22, 0x00, 0x20, 0x01, 0x20, 0x00, 0x54, 0x1b, 0x22, 0x01,
    0x42, 0x20, 0x86, 0x42, 0x04, 0x84, 0x37, 0x03, 0x10, 0x20, 0x02, 0x20,
    0x00, 0x20, 0x01, 0x7d, 0x42, 0x20, 0x86, 0x42, 0x04, 0x84, 0x37, 0x03,
    0x08 ]

run_cmd do
  let wasm ← IO.FS.readBinFile
    ((System.FilePath.mk (← Lean.getFileName)).parent.getD "." / "../contract/target/wasm32v1-none/release/fee_split_contract.wasm")
  unless (wasm.extract 0x90 0xc1).data.toList.map UInt8.toNat == body do
    throwError "compiled arithmetic fragment differs from the checked bytes"

/-- Evaluate only this straight-line integer fragment. The stack head is the top.
    Local 2 denotes the frame base, abstracted to zero. Stores capture their operands.
    The decoder fuses adjacent instructions only in the patterns below. -/
def exec (a b : Word) (saved : Option Word) (stack : List Word) :
    List Nat → Option (Word × Word)
  | 0x20 :: 0 :: rest => exec a b saved (a :: stack) rest
  | 0x20 :: 1 :: rest => exec a b saved (b :: stack) rest
  | 0x20 :: 2 :: rest => exec a b saved (0 :: stack) rest
  | 0x22 :: 0 :: rest => stack.head? >>= fun v => exec v b saved stack rest
  | 0x22 :: 1 :: rest => stack.head? >>= fun v => exec a v saved stack rest
  | 0x42 :: 32 :: 0x88 :: rest =>
    match stack with
    | v :: tail => exec a b saved ((v >>> 32) :: tail) rest
    | _ => none
  | 0x54 :: 0x1b :: rest =>
    match stack with
    | y :: x :: right :: left :: tail =>
      exec a b saved ((if x < y then left else right) :: tail) rest
    | _ => none
  | 0x7d :: rest =>
    match stack with
    | y :: x :: tail => exec a b saved ((x - y) :: tail) rest
    | _ => none
  | 0x42 :: 32 :: 0x86 :: 0x42 :: 4 :: 0x84 :: 0x37 :: 3 :: offset :: rest =>
    match offset, stack, saved with
    | 16, [v, _], none => exec a b (some (tag v)) [] rest
    | 8, [v, _], some fee => if rest.isEmpty then some (tag v, fee) else none
    | _, _, _ => none
  | _ => none

theorem decoded (x y : Word) :
    exec x y none [] body =
      let amount := x >>> 32
      let requested := y >>> 32
      let fee := if requested < amount then requested else amount
      some (tag (amount - fee), tag fee) := by
  rfl

/-- The preceding ABI tag tests are modeled directly. -/
def storeWords (x y : Word) : Option (Word × Word) :=
  if x &&& 255 = 4 ∧ y &&& 255 = 4 then exec x y none [] body else none

theorem tag_byte (x : Word) : tag x &&& 255 = 4 := by
  have zero : (x <<< 32) &&& 255 = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i hi
    have mask : (255 : Word) = (BitVec.allOnes 8).setWidth 64 := rfl
    rw [mask]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_allOnes]
    by_cases h : i < 32
    · simp [h]
    · simp [show ¬ i < 8 by omega]
  rw [tag, BitVec.and_or_distrib_right, zero, BitVec.zero_or]
  rfl

theorem payload (x : Std.U32) : encode x >>> 32 = x.bv.setWidth 64 := by
  rw [encode, tag, BitVec.ushiftRight_or_distrib, show (4 : Word) >>> 32 = 0#64 by rfl, BitVec.or_zero]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth_of_le (by decide),
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have bound : x.bv.toNat < 2 ^ 32 := x.bv.isLt
  omega

theorem agrees_with_extraction (amount requested : Std.U32) :
    fee_split_aeneas.FeeSplitContract.split () amount requested
      ⦃ net charged => storeWords (encode amount) (encode requested) =
        some (encode net, encode charged) ⦄ := by
  apply WP.spec_mono (FeeSplitProof.split_exact_fee () amount requested)
  rintro ⟨net, charged⟩ h
  simp only [WP.uncurry'] at h ⊢
  obtain ⟨total, exactFee, _⟩ := h
  change net.bv.toNat + charged.bv.toNat = amount.bv.toNat at total
  change charged.bv.toNat = min amount.bv.toNat requested.bv.toNat at exactFee
  have widen (x : Std.U32) : (x.bv.setWidth 64).toNat = x.bv.toNat :=
    BitVec.toNat_setWidth_of_le (by decide)
  have fee : (if requested.bv.setWidth 64 < amount.bv.setWidth 64 then
      requested.bv.setWidth 64 else amount.bv.setWidth 64) = charged.bv.setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.lt_def, widen]
    split <;> rw [widen] <;> omega
  have diff : amount.bv.setWidth 64 - charged.bv.setWidth 64 = net.bv.setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le, widen, widen, widen]
    · omega
    · rw [BitVec.le_def, widen, widen]
      omega
  have valid (x : Std.U32) : encode x &&& 255 = 4 := tag_byte _
  simp only [storeWords, valid, and_self, ite_true, decoded, payload, fee, diff]
  rfl

end FeeWords

#assert_module_standard_axioms
