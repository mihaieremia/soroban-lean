import SorobanLean.Host.LedgerImport
import SorobanLean.Wasm.CheckedArithmetic

namespace Remaining
open SorobanLean.Host SorobanLean.Wasm.CheckedArithmetic
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open Lean Elab Term in
elab "loadGuest" : term => do
  let some file ← IO.getEnv "SRBL_WASM" | throwError "expected guest path"
  let bytes ← IO.FS.readBinFile file
  return toExpr (bytes.data.toList.map UInt8.toNat)

def guest : Bytes := loadGuest

/-- Validated one-function module with x.3, x.8 and no start.
Memory, immutable global and exports precede the single code body.
The build checker separately requires the exact data and metadata suffix. -/
def header : Bytes := [
  0,97,115,109,1,0,0,0, 1,5,1,96,0,1,126,
  2,13,2,1,120,1,51,0,0,1,120,1,56,0,0, 3,2,1,0,
  5,3,1,0,16, 6,9,1,127,0,65,128,128,192,0,11,
  7,26,3,6,109,101,109,111,114,121,2,0,9,114,101,109,97,105,110,105,110,103,0,2,1,95,3,0,
  10,52,1,50,2,1,126,2,127]

/-- Word-producing imports have already succeeded in this fragment.
The exact locals are i64, i32, i32. Recognize rustc's uncompressed call indices. -/
def exec (seq deadline local0 : Word) (local1 local2 : U32)
    (stack : List SorobanLean.Wasm.CheckedArithmetic.Value) : Bytes → Option Word
  | [11] => match stack with | [.i64 w] => some w | _ => none
  | 16 :: 128 :: 128 :: 128 :: 128 :: 0 :: bs =>
    exec seq deadline local0 local1 local2 (.i64 seq :: stack) bs
  | 16 :: 129 :: 128 :: 128 :: 128 :: 0 :: bs =>
    exec seq deadline local0 local1 local2 (.i64 deadline :: stack) bs
  | 33 :: 0 :: bs =>
    match stack with
    | .i64 w :: xs => exec seq deadline w local1 local2 xs bs
    | _ => none
  | 65 :: 0 :: bs => exec seq deadline local0 local1 local2 (.i32 0 :: stack) bs
  | 66 :: 32 :: 136 :: 167 :: bs =>
    match stack with
    | .i64 x :: xs => exec seq deadline local0 local1 local2 (.i32 ((x >>> 32).setWidth 32) :: xs) bs
    | _ => none
  | 34 :: i :: bs =>
    match i, stack with
    | 1, .i32 x :: _ => exec seq deadline local0 x local2 stack bs
    | 2, .i32 x :: _ => exec seq deadline local0 local1 x stack bs
    | _, _ => none
  | 32 :: i :: bs => do
    let x ← match i with
      | 0 => some (SorobanLean.Wasm.CheckedArithmetic.Value.i64 local0)
      | 1 => some (.i32 local1)
      | 2 => some (.i32 local2)
      | _ => none
    exec seq deadline local0 local1 local2 (x :: stack) bs
  | 107 :: bs =>
    match stack with
    | .i32 y :: .i32 x :: xs => exec seq deadline local0 local1 local2 (.i32 (x - y) :: xs) bs
    | _ => none
  | 75 :: bs =>
    match stack with
    | .i32 y :: .i32 x :: xs =>
      exec seq deadline local0 local1 local2 (.i32 (if y < x then 1 else 0) :: xs) bs
    | _ => none
  | 27 :: bs =>
    match stack with
    | .i32 c :: .i32 y :: .i32 x :: xs =>
      exec seq deadline local0 local1 local2 (.i32 (if c = 0 then y else x) :: xs) bs
    | _ => none
  | 173 :: 66 :: 32 :: 134 :: 66 :: 4 :: 132 :: bs =>
    match stack with
    | .i32 x :: xs => exec seq deadline local0 local1 local2 (.i64 (encode x) :: xs) bs
    | _ => none
  | _ => none

def remaining (raw : Bytes) (seq deadline : Word) : Option Word :=
  if raw.take header.length = header then
    exec seq deadline 0 0 0 [] ((raw.drop header.length).take 45)
  else none

theorem encoded (x : U32) : Value.fromU32 x = encode x := by
  rw [Value.fromU32, Value.packFields_shift_or]
  simp [encode, Value.Tag.u32Val]

theorem compiled (seq deadline : U32) :
    remaining guest (Value.fromU32 seq) (Value.fromU32 deadline) =
      some (Value.fromU32 (BitVec.ofNat 32 (deadline.toNat - seq.toNat))) := by
  rw [encoded, encoded, encoded]
  change some (encode (if (if ((encode deadline >>> 32).setWidth 32) <
      ((encode deadline >>> 32).setWidth 32 - (encode seq >>> 32).setWidth 32)
      then (1 : U32) else 0) = 0 then
      ((encode deadline >>> 32).setWidth 32 - (encode seq >>> 32).setWidth 32) else 0)) = _
  rw [unpack, unpack]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
  split <;>
    simp [BitVec.lt_def, BitVec.toNat_sub, BitVec.toNat_ofNat] at * <;> omega

/-- The modeled charges are for the two imports, at the supplied fuel
boundaries. Instantiation, dispatch and post-return VM fuel remain assumptions. -/
theorem sdk (ctx : LedgerContext.Info) (rates : Meter.Schedule) (first second : UInt64)
    (s : Budget.State) (w : Word)
    (sequence : ((Meter.ledgerSequence ctx).invoke rates first s).1 = .ok (.ok ctx.sequence))
    (deadline : (LedgerImport.invoke ctx rates second
      ((Meter.ledgerSequence ctx).invoke rates first s).2).1 = .ok w) :
    ∃ ttl, SorobanLean.SDK.Storage.max_ttl (some ctx) = .ok ttl ∧
      remaining guest (Value.fromU32 ctx.sequence) w = some (Value.fromU32 ttl.toBitVec) ∧
      Meter.Fits s ((Meter.ledgerSequence ctx).trace rates first) := by
  obtain ⟨bits, read, bound, _⟩ := LedgerImport.sdk_success ctx rates second _ w deadline
  have canon : w = Value.fromU32 bits := by
    have h := deadline
    unfold LedgerImport.invoke at h
    revert h
    generalize (Meter.maxLiveUntil ctx).invoke rates second
      ((Meter.ledgerSequence ctx).invoke rates first s).2 = pair
    obtain ⟨res, _⟩ := pair
    cases res with
    | error => simp
    | ok v =>
      cases v with
      | error e => cases e; simp
      | ok b =>
        intro h
        have eq := Except.ok.inj h
        rw [← eq, Value.tryU32_fromU32] at read
        cases Option.some.inj read
        exact eq.symm
  refine ⟨UInt32.ofNat (bits.toNat - ctx.sequence.toNat), ?_, ?_,
    ((Meter.ledgerSequence ctx).invoke_iff rates first s _ |>.mp sequence).1⟩
  · rw [SorobanLean.SDK.Storage.max_ttl, bound, SorobanLean.SDK.Ledger.sequence,
        LedgerContext.ledger_sequence]
    rfl
  · rw [canon, compiled]
    rfl

end Remaining
#assert_module_standard_axioms
