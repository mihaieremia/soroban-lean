import CreditProof.Artifact
import SorobanLean.Wasm.Eval
import SorobanLean.Wasm.Quote
import SorobanLean.Wasm.Artifact
import SorobanLean.Host.GuestU64

namespace CreditProof.WasmProof

open SorobanLean.Wasm
open SorobanLean.Host

def credit (core : Module) (balance amount : BitVec 64) : Except Trap (BitVec 64) :=
  GuestU64.runExport core "credit" #[balance, amount] 100

private def firstObject : BitVec 64 := BitVec.ofNat 64 (2^56)
private def lastInline : BitVec 64 := firstObject - 1
private def maxU64 : BitVec 64 := BitVec.ofNat 64 (2^64 - 1)

def cases : List (BitVec 64 × BitVec 64 × Except Trap (BitVec 64)) :=
  [(0, 0, .ok 0),
   (19, 23, .ok 42),
   (lastInline, 0, .ok lastInline),
   (lastInline, 1, .ok firstObject),
   (firstObject, 0, .ok firstObject),
   (0, firstObject, .ok firstObject),
   (firstObject, firstObject, .ok (firstObject + firstObject)),
   (maxU64, 0, .ok maxU64),
   (maxU64, 1, .error .unreachable),
   (maxU64, maxU64, .error .unreachable)]

-- These executions may write linear memory but do not read its bytes.
-- Preserve its representation and compute sizes without allocating a list of bytes.
private theorem replicateExists (count : Nat) (byte : BitVec 8) :
    ∃ memory : Array (BitVec 8), memory = Array.replicate count byte := ⟨_, rfl⟩

@[local cbv_opaque]
private noncomputable def repeatedBytes (count : Nat) (byte : BitVec 8) : Array (BitVec 8) :=
  Classical.choose (replicateExists count byte)

@[local cbv_opaque]
private def setByte (bytes : Array (BitVec 8)) (index : Nat) (byte : BitVec 8) :
    Array (BitVec 8) :=
  bytes.setIfInBounds index byte

@[local cbv_eval]
private theorem reduceReplicate (count : Nat) (byte : BitVec 8) :
    Array.replicate count byte = repeatedBytes count byte := (Classical.choose_spec (replicateExists count byte)).symm

@[local cbv_eval]
private theorem reduceSet (bytes : Array (BitVec 8)) (index : Nat) (byte : BitVec 8) :
    bytes.setIfInBounds index byte = setByte bytes index byte := rfl

@[local cbv_eval]
private theorem repeatedBytesSize (count : Nat) (byte : BitVec 8) :
    (repeatedBytes count byte).size = count := by rw [← reduceReplicate]; exact Array.size_replicate

@[local cbv_eval]
private theorem setByteSize (bytes : Array (BitVec 8)) (index : Nat) (byte : BitVec 8) :
    (setByte bytes index byte).size = bytes.size := Array.size_setIfInBounds

@[local cbv_opaque]
private def writeBytes (bytes : Memory.LinearMemory) (start : Nat) (contents : List Memory.Byte) :
    Memory.LinearMemory := Memory.writeBytes bytes start contents

@[local cbv_eval]
private theorem reduceWrite (bytes : Memory.LinearMemory) (start : Nat) (contents : List Memory.Byte) :
    Memory.writeBytes bytes start contents = writeBytes bytes start contents := rfl

@[local cbv_eval]
private theorem writeBytesSize (bytes : Memory.LinearMemory) (start : Nat) (contents : List Memory.Byte) :
    (writeBytes bytes start contents).size = bytes.size := Memory.writeBytes_size bytes start contents

set_option maxRecDepth 8192 in
def_wasm_module compiledModule for CreditProof.Artifact.bytes

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 2000000 in
private theorem decoded : Binary.decode CreditProof.Artifact.bytes = .ok compiledModule := by
  cbv

set_option maxRecDepth 8192 in
private theorem validated : Validate.validate compiledModule = .ok () := by cbv

set_option maxRecDepth 8192 in
private theorem compatible : SorobanMeta.check compiledModule 30 = .ok ⟨29, 0⟩ := by cbv

private def resultMatches (actual expected : Except Trap (BitVec 64)) : Bool :=
  match actual, expected with
  | .ok actual, .ok expected => actual == expected
  | .error actual, .error expected => decide (actual = expected)
  | _, _ => false

private theorem matches_sound {actual expected : Except Trap (BitVec 64)}
    (matched : resultMatches actual expected = true) : actual = expected := by
  cases actual <;> cases expected <;> simp_all [resultMatches]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 2000000 in
private theorem casesChecked :
    cases.all (fun (balance, amount, result) => resultMatches (credit compiledModule balance amount) result)
      = true := by cbv

/-- The compiled checked-credit export handles immediate and object U64 inputs,
    the first object-valued sum, and overflow traps in the Lean Wasm model. -/
theorem credit_cases : Artifact.Satisfies CreditProof.Artifact.bytes 30
    (fun core => ∀ (c : BitVec 64 × BitVec 64 × Except Trap (BitVec 64)), c ∈ cases →
      credit core c.1 c.2.1 = c.2.2) := by
  refine ⟨⟨compiledModule, ⟨29, 0⟩, decoded, validated, compatible⟩, ?_⟩
  intro ⟨balance, amount, expected⟩ member
  have passed := List.all_eq_true.mp casesChecked _ member
  exact matches_sound passed

section SymbolicReplay

private structure Pair where
  balance : BitVec 64
  amount : BitVec 64

@[local cbv_opaque]
private def balance (p : Pair) : BitVec 64 := p.balance

@[local cbv_opaque]
private def amount (p : Pair) : BitVec 64 := p.amount

@[local cbv_opaque]
private def total (p : Pair) : BitVec 64 := amount p + balance p

@[local cbv_opaque]
private def inlineWire (x : BitVec 64) : BitVec 64 := GuestU64.encodeInline x

@[local cbv_opaque]
private def wrappedWire (x : BitVec 64) : BitVec 32 := Integer.wrapI64 (inlineWire x)

@[local cbv_opaque]
private def shiftedResult (x : BitVec 64) : BitVec 64 := x <<< 8

private theorem encodeSmall (table : GuestU64.Table) (x : BitVec 64)
    (small : x.toNat < GuestU64.smallMaxExclusive) :
    GuestU64.encode table x = .ok (inlineWire x, table) := by
  simp [GuestU64.encode, small, inlineWire]

private theorem encodeBigFirst (x : BitVec 64) (large : GuestU64.smallMaxExclusive ≤ x.toNat) :
    GuestU64.encode #[] x = .ok (64, #[x]) := by
  unfold GuestU64.encode
  rw [ite_eq_right (Nat.not_lt.mpr large)] <;> rfl

private theorem encodeBigSecond (first x : BitVec 64) (large : GuestU64.smallMaxExclusive ≤ x.toNat) :
    GuestU64.encode #[first] x = .ok (8589934656, #[first, x]) := by
  unfold GuestU64.encode
  rw [ite_eq_right (Nat.not_lt.mpr large)]
  cbv

@[local cbv_eval]
private theorem wrapInline (x : BitVec 64) : Integer.wrapI64 (inlineWire x) = wrappedWire x := rfl

private theorem inlineNat (x : BitVec 64) :
    (inlineWire x).toNat = (x.toNat % 2^56) * 256 + 6 := by
  rw [inlineWire, GuestU64.encodeInline, SorobanLean.Host.Value.pack_nat, BitVec.toNat_setWidth]
  rfl

private theorem maskInline (x : BitVec 64) :
    Integer.evalBin .and (wrappedWire x) 255#32 = .ok 6#32 := by
  change Except.ok ((wrappedWire x) &&& 255#32) = Except.ok 6#32
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, wrappedWire, Integer.wrapI64, BitVec.toNat_setWidth, inlineNat]
  change ((x.toNat % 2^56 * 256 + 6) % 2^32 &&& (2^8 - 1)) = 6
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide : 2^8 ∣ 2^32)]
  omega

private theorem shrInline (x : BitVec 64) (small : x.toNat < GuestU64.smallMaxExclusive) :
    Integer.evalBin .shrU (inlineWire x) 8#64 = .ok x := by
  change x.toNat < 2^56 at small
  change Except.ok (inlineWire x >>> 8) = Except.ok x
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, inlineNat, Nat.mod_eq_of_lt small]
  omega

private theorem shiftOutput (x : BitVec 64) :
    Integer.evalBin .shl x 8#64 = .ok (shiftedResult x) := rfl

private theorem orOutput (x : BitVec 64) (small : x.toNat < GuestU64.smallMaxExclusive) :
    Integer.evalBin .or (shiftedResult x) 6#64 = .ok (inlineWire x) := by
  change x.toNat < 2^56 at small
  change Except.ok ((shiftedResult x) ||| 6#64) = Except.ok (inlineWire x)
  congr 1
  have roundtrip : (x.setWidth 56).setWidth 64 = x := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt x.isLt]
  have packed := @BitVec.setWidth_append_eq_shiftLeft_setWidth_or 56 8 64 (x.setWidth 56) 6#8
  rw [BitVec.setWidth_eq, roundtrip] at packed
  exact packed.symm

private theorem decodeSmall (table : GuestU64.Table) (x : BitVec 64)
    (small : x.toNat < GuestU64.smallMaxExclusive) :
    GuestU64.decode table (inlineWire x) = .ok x := GuestU64.decode_inline table x small

@[local cbv_eval]
private theorem addOperands (p : Pair) (tail : List Value) :
    Operands.evalNumeric (.bin .i64 .add) (.i64 (balance p) :: .i64 (amount p) :: tail) =
    .ok (.i64 (total p) :: tail) := rfl

private theorem geSuccess (p : Pair) (fits : (amount p).toNat + (balance p).toNat < 2^64) :
    Integer.evalRel .geU (total p) (amount p) = 1#32 := by
  have h : (amount p).ule (total p) = true := by
    simp [total, BitVec.ule, BitVec.toNat_add, Nat.mod_eq_of_lt fits]
  simp [Integer.evalRel, h]

private theorem ltSmall (p : Pair) (small : (total p).toNat < GuestU64.smallMaxExclusive) :
    Integer.evalRel .ltU (total p) 72057594037927936#64 = 1#32 := by
  have h : (total p).ult 72057594037927936#64 = true := by
    simp only [BitVec.ult, decide_eq_true_eq]
    exact small
  simp [Integer.evalRel, h]

private theorem ltBig (p : Pair) (big : GuestU64.smallMaxExclusive ≤ (total p).toNat) :
    Integer.evalRel .ltU (total p) 72057594037927936#64 = 0#32 := by
  have h : (total p).ult 72057594037927936#64 = false := by
    simp only [BitVec.ult, decide_eq_false_iff_not]
    exact Nat.not_lt.mpr big
  simp [Integer.evalRel, h]

private theorem geOverflow (p : Pair) (overflow : 2^64 ≤ (amount p).toNat + (balance p).toNat) :
    Integer.evalRel .geU (total p) (amount p) = 0#32 := by
  have b := (balance p).isLt
  have a := (amount p).isLt
  have bound : (amount p).toNat + (balance p).toNat - 2^64 < 2^64 := by omega
  have h : (amount p).ule (total p) = false := by
    apply Bool.eq_false_of_ne_true
    simp only [BitVec.ule, decide_eq_true_eq, total, BitVec.toNat_add, Nat.mod_eq_sub_mod overflow,
      Nat.mod_eq_of_lt bound]
    omega
  simp [Integer.evalRel, h]

-- Closed VM operations can reduce directly. For a symbolic operand, reuse only
-- equalities proved in the replay's local context and let the kernel check each rewrite.
open Lean Meta Sym in
private def contextualRewrite : Meta.Sym.Simp.Simproc := fun e => do
  if !e.hasFVar then return .rfl
  for decl in ← getLCtx do
    let_expr Eq _ lhs rhs := decl.type | continue
    if lhs.getAppFn == e.getAppFn && (← Sym.isDefEqI lhs e) then
      return .step (← Sym.shareCommon rhs) decl.toExpr (contextDependent := true)
  return .rfl (contextDependent := true)

local cbv_simproc cbv_eval symbolicRel (Integer.evalRel _ _ _) := contextualRewrite
local cbv_simproc cbv_eval symbolicBin (Integer.evalBin _ _ _) := contextualRewrite
local cbv_simproc cbv_eval symbolicEncode (GuestU64.encode _ _) := contextualRewrite
local cbv_simproc cbv_eval symbolicDecode (GuestU64.decode _ _) := contextualRewrite

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000
set_option pp.maxSteps 1000

private def expected (p : Pair) : Except Trap (BitVec 64) :=
  if (amount p).toNat + (balance p).toNat < 2^64 then .ok (total p) else .error .unreachable

private theorem sumLarge (p : Pair)
    (fits : (amount p).toNat + (balance p).toNat < 2^64)
    (large : GuestU64.smallMaxExclusive ≤ (balance p).toNat ∨
      GuestU64.smallMaxExclusive ≤ (amount p).toNat) :
    GuestU64.smallMaxExclusive ≤ (total p).toNat := by
  rw [total, BitVec.toNat_add, Nat.mod_eq_of_lt fits]
  omega

private theorem bothInline (p : Pair)
    (hb : (balance p).toNat < GuestU64.smallMaxExclusive)
    (ha : (amount p).toNat < GuestU64.smallMaxExclusive) :
    credit compiledModule (balance p) (amount p) = expected p := by
  have fits : (amount p).toNat + (balance p).toNat < 2^64 := by
    unfold GuestU64.smallMaxExclusive at hb ha
    omega
  rw [expected, ite_eq_left fits]
  have encodeB := encodeSmall #[] (balance p) hb
  have encodeA := encodeSmall #[] (amount p) ha
  have maskB := maskInline (balance p)
  have maskA := maskInline (amount p)
  have shrB := shrInline (balance p) hb
  have shrA := shrInline (amount p) ha
  have ge := geSuccess p fits
  by_cases small : (total p).toNat < GuestU64.smallMaxExclusive
  · have lt := ltSmall p small
    have shl := shiftOutput (total p)
    have combine := orOutput (total p) small
    have decode := decodeSmall #[] (total p) small
    cbv
  · have lt := ltBig p (Nat.not_lt.mp small)
    cbv

private theorem inlineObject (p : Pair)
    (hb : (balance p).toNat < GuestU64.smallMaxExclusive)
    (ha : GuestU64.smallMaxExclusive ≤ (amount p).toNat) :
    credit compiledModule (balance p) (amount p) = expected p := by
  unfold expected
  have encodeB := encodeSmall #[] (balance p) hb
  have encodeA := encodeBigFirst (amount p) ha
  have maskB := maskInline (balance p)
  have shrB := shrInline (balance p) hb
  split
  · rename_i fits
    have ge := geSuccess p fits
    have lt := ltBig p (sumLarge p fits (.inr ha))
    cbv
  · rename_i overflow
    have ge := geOverflow p (Nat.not_lt.mp overflow)
    cbv

private theorem objectInline (p : Pair)
    (hb : GuestU64.smallMaxExclusive ≤ (balance p).toNat)
    (ha : (amount p).toNat < GuestU64.smallMaxExclusive) :
    credit compiledModule (balance p) (amount p) = expected p := by
  unfold expected
  have encodeB := encodeBigFirst (balance p) hb
  have encodeA := encodeSmall #[balance p] (amount p) ha
  have maskA := maskInline (amount p)
  have shrA := shrInline (amount p) ha
  split
  · rename_i fits
    have ge := geSuccess p fits
    have lt := ltBig p (sumLarge p fits (.inl hb))
    cbv
  · rename_i overflow
    have ge := geOverflow p (Nat.not_lt.mp overflow)
    cbv

private theorem bothObject (p : Pair)
    (hb : GuestU64.smallMaxExclusive ≤ (balance p).toNat)
    (ha : GuestU64.smallMaxExclusive ≤ (amount p).toNat) :
    credit compiledModule (balance p) (amount p) = expected p := by
  unfold expected
  have encodeB := encodeBigFirst (balance p) hb
  have encodeA := encodeBigSecond (balance p) (amount p) ha
  split
  · rename_i fits
    have ge := geSuccess p fits
    have lt := ltBig p (sumLarge p fits (.inl hb))
    cbv
  · rename_i overflow
    have ge := geOverflow p (Nat.not_lt.mp overflow)
    cbv

private theorem allInputs (b a : BitVec 64) :
    credit compiledModule b a =
      if b.toNat + a.toNat < 2^64 then .ok (b + a) else .error .unreachable := by
  let p : Pair := ⟨b, a⟩
  have replayed : credit compiledModule (balance p) (amount p) = expected p := by
    by_cases hb : (balance p).toNat < GuestU64.smallMaxExclusive
    · by_cases ha : (amount p).toNat < GuestU64.smallMaxExclusive
      · exact bothInline p hb ha
      · exact inlineObject p hb (Nat.not_lt.mp ha)
    · by_cases ha : (amount p).toNat < GuestU64.smallMaxExclusive
      · exact objectInline p (Nat.not_lt.mp hb) ha
      · exact bothObject p (Nat.not_lt.mp hb) (Nat.not_lt.mp ha)
  change credit compiledModule b a =
      (if a.toNat + b.toNat < 2^64 then .ok (a + b) else .error .unreachable) at replayed
  simpa only [Nat.add_comm a.toNat b.toNat, BitVec.add_comm a b] using replayed

/-- For every pair of U64 inputs, the compiled export returns the exact sum if
    it fits in U64 and traps on overflow in the Lean Wasm model. -/
theorem credit_correct : Artifact.Satisfies CreditProof.Artifact.bytes 30
    (fun core => ∀ balance amount : BitVec 64,
      credit core balance amount =
        if balance.toNat + amount.toNat < 2^64 then .ok (balance + amount)
        else .error .unreachable) :=
  ⟨⟨compiledModule, ⟨29, 0⟩, decoded, validated, compatible⟩, allInputs⟩

/-- The object-valued input domain follows from the full U64 theorem. -/
theorem credit_objects : Artifact.Satisfies CreditProof.Artifact.bytes 30
    (fun core => ∀ balance amount : BitVec 64,
      GuestU64.smallMaxExclusive ≤ balance.toNat → GuestU64.smallMaxExclusive ≤ amount.toNat →
      credit core balance amount =
        if balance.toNat + amount.toNat < 2^64 then .ok (balance + amount)
        else .error .unreachable) := by
  obtain ⟨loaded, correct⟩ := credit_correct
  exact ⟨loaded, fun balance amount _ _ => correct balance amount⟩

end SymbolicReplay

end CreditProof.WasmProof
