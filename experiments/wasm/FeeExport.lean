import FeeSteps

namespace FeeExport
open FeeWords WasmPilot Val

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def entered (app : σ) (mem : Memory) (x y : Word) : Activation σ :=
  ⟨{initial app mem with sp := BitVec.ofNat 32 frame}, i64 x, i64 y, i32 (BitVec.ofNat 32 frame), []⟩

theorem alloc_ok (app : σ) (mem : Memory) (x y : Word) :
    steps program 8 ⟨initial app mem, i64 x, i64 y, i32 0, []⟩ (program.entry.take 19) =
      some (entered app mem x y) := by
  let t := BitVec.ofNat 32 limit - BitVec.ofNat 32 32
  change some (Activation.mk {initial app mem with sp := t} (i64 x) (i64 y) (i32 t) []) = _
  rw [show t = BitVec.ofNat 32 frame by rfl]
  rfl

theorem entry_ok (app : σ) (mem : Memory) (x y : Word)
    (hx : x &&& 255 = 4) (hy : y &&& 255 = 4) :
    enter program (initial app mem) x y = some (entered app mem x y) := by
  unfold enter
  rw [alloc_ok]
  change (steps program 4 {(entered app mem x y) with stack :=
    [i64 (BitVec.ofNat 64 4), i64 (x &&& 255)]} [82,13,0] >>= fun first =>
      steps program 8 first ((program.entry.drop 30).take 11)) = _
  rewrite [hx]
  change steps program 4 {(entered app mem x y) with stack :=
    [i64 (BitVec.ofNat 64 4), i64 (y &&& 255)]} [82,13,0] = _
  rewrite [hy]
  rfl

def pick (x y : Word) : Word :=
  if (if (y >>> 32) < (x >>> 32) then 1 else 0 : BitVec 32) = 0 then x >>> 32 else y >>> 32

def words (x y : Word) : Pair := (tag ((x >>> 32) - pick x y), tag (pick x y))

def pending (app : σ) (mem : Memory) (a b : Word) (pair : Pair) : Activation σ :=
  entered app (written mem pair) a b

theorem middle_ok (app : σ) (mem : Memory) (x y : Word) :
    middle program (entered app mem x y) =
      some (pending app mem (x >>> 32) (pick x y) (words x y)) := by
  unfold middle
  rw [arithmetic_bytes]
  rfl

theorem fragment (x y : Word) :
    exec x y none [] body = some (words x y) := by
  rw [← WasmPilot.agrees x y (BitVec.ofNat 32 frame)]
  rfl

theorem finish_ok (app : σ) (mem : Memory) (a b : Word) (pair : Pair) :
    finish program (pending app mem a b pair) = some (handle, completed app mem pair) := by
  change some (handle, World.mk app (written mem pair) (BitVec.ofNat 32 limit)
    (some (load (written mem pair) (frame+8), load (written mem pair) (frame+16)))) = _
  rw [loaded]
  rfl

theorem call (app : σ) (mem : Memory) (x y : Word)
    (hx : x &&& 255 = 4) (hy : y &&& 255 = 4) :
    invoke pinned (initial app mem) x y = some (handle, completed app mem (words x y)) := by
  unfold invoke
  rw [FeeExport.decoded]
  change (enter program (initial app mem) x y >>= fun start =>
    middle program start >>= finish program) = _
  rw [entry_ok app mem x y hx hy]
  change (middle program (entered app mem x y) >>= finish program) = _
  rw [middle_ok]
  exact finish_ok _ _ _ _ _

open Aeneas Aeneas.Std Result

/-- All canonical arguments return two canonical U32s in ABI order. The exact
    final world includes the application, memory and restored global. -/
theorem split_correct (app : σ) (mem : Memory) (amount requested : Std.U32) :
    ∃ net charged : Std.U32,
      invoke pinned (initial app mem) (encode amount) (encode requested) =
        some (handle, completed app mem (encode net, encode charged)) ∧
      net.val + charged.val = amount.val ∧ charged.val = min amount.val requested.val := by
  obtain ⟨⟨net, charged⟩, hfee, hraw⟩ :=
    WP.spec_exists (WP.spec_and (FeeSplitProof.split_exact_fee () amount requested)
      (FeeWords.agrees_with_extraction amount requested))
  simp only [WP.uncurry'] at hfee hraw
  have hx : encode amount &&& 255 = 4 := tag_byte _
  have hy : encode requested &&& 255 = 4 := tag_byte _
  simp only [storeWords, hx, hy, and_self, ite_true, fragment, Option.some.injEq] at hraw
  refine ⟨net, charged, ?_, hfee.1, hfee.2.1⟩
  rw [call app mem _ _ hx hy, hraw]

end FeeExport

#assert_module_standard_axioms
