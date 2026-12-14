import Aeneas

/-! # Records that track token custody

A pool contract keeps a record (for example a reserve map `token ↦ amount`) of what it holds and
moves tokens with token-contract calls. The reconciliation invariant is *record tracks custody*:
for each token `t`, the change in the recorded amount equals the change in the pool's balance at the
token contract.

This module is model-independent. Balances are any function `bal : σ → Tok → Holder → Int`. A
token call is a `Move` (token, source, destination, amount), and its exact effect is `MoveEffect`:
every holder's balance of every token changes by `Move.delta`. Steps that move no tokens (storage
writes, events, balance queries) are `Frame` steps. Along a `Trace` of such steps the pool's
balance of `t` changes by `custodyDelta` (`Trace.balance`), the signed sum of the amounts of the
moves with matching token. Self-moves count zero, and the same token may appear on both sides
(aliasing).

`TracksCustody` relates a record to custody between two states. `tracksCustody_of_trace` settles it
from the record's own delta, and `reconciled_preserved` / `covered_preserved` turn it into the
invariants `record = custody` and `record ≤ custody`.

The swap section is the canonical counterexample. A reserve update that reads both reserves before
writing either (`staleSwapUpdate`) tracks custody when the two tokens differ. When they coincide, it
loses the credit: the second write overwrites the first, so tracking fails whenever the inbound
amount is non-zero (`staleSwapUpdate_breaks_tracking`). The read-after-write update
(`freshSwapUpdate`) tracks custody in all cases.

The SAC and OpenZeppelin FungibleToken instances are in `CustodySac`.
-/

namespace SorobanLeanAeneas.Custody

/-- One token movement: `amount` of `token` from `src` to `dst`. -/
structure Move (Tok Holder : Type) where
  token : Tok
  src : Holder
  dst : Holder
  amount : Int

variable {Tok Holder σ : Type} [DecidableEq Tok] [DecidableEq Holder]

/-- Signed change of `h`'s balance of `t` caused by `m` (zero for a self-move). -/
def Move.delta (m : Move Tok Holder) (t : Tok) (h : Holder) : Int :=
  if m.token = t then (if m.dst = h then m.amount else 0) - (if m.src = h then m.amount else 0)
  else 0

/-- Net change of `h`'s balance of `t` over a list of moves. -/
def custodyDelta (ms : List (Move Tok Holder)) (t : Tok) (h : Holder) : Int :=
  (ms.map fun m => m.delta t h).sum

@[simp] theorem custodyDelta_nil (t : Tok) (h : Holder) :
    custodyDelta ([] : List (Move Tok Holder)) t h = 0 := rfl

@[simp] theorem custodyDelta_cons (m : Move Tok Holder) (ms : List (Move Tok Holder))
    (t : Tok) (h : Holder) :
    custodyDelta (m :: ms) t h = m.delta t h + custodyDelta ms t h := by
  simp [custodyDelta]

theorem custodyDelta_append (ms ns : List (Move Tok Holder)) (t : Tok) (h : Holder) :
    custodyDelta (ms ++ ns) t h = custodyDelta ms t h + custodyDelta ns t h := by
  simp [custodyDelta]

theorem Move.delta_self (m : Move Tok Holder) (hSelf : m.src = m.dst) (t : Tok) (h : Holder) :
    m.delta t h = 0 := by
  unfold Move.delta; rw [hSelf]; simp

theorem Move.delta_other_token (m : Move Tok Holder) {t : Tok} (hNe : m.token ≠ t) (h : Holder) :
    m.delta t h = 0 := by
  simp [Move.delta, hNe]

/-- Balances of every holder in every token, as a function of the state. -/
abbrev Balances (σ Tok Holder : Type) := σ → Tok → Holder → Int

/-- `s'` is `s` after the token movement `m`, as far as balances are concerned. -/
def MoveEffect (bal : Balances σ Tok Holder) (m : Move Tok Holder) (s s' : σ) : Prop :=
  ∀ t h, bal s' t h = bal s t h + m.delta t h

/-- A step that moves no tokens. -/
def Frame (bal : Balances σ Tok Holder) (s s' : σ) : Prop :=
  ∀ t h, bal s' t h = bal s t h

/-- A straight-line flow step: a token movement or a step that moves no tokens. -/
inductive Step (Tok Holder : Type) where
  | move (m : Move Tok Holder)
  | frame

/-- The token movements of a flow, in order. -/
def Step.moves : List (Step Tok Holder) → List (Move Tok Holder)
  | [] => []
  | .move m :: rest => m :: Step.moves rest
  | .frame :: rest => Step.moves rest

omit [DecidableEq Tok] [DecidableEq Holder] in
@[simp] theorem Step.moves_append (xs ys : List (Step Tok Holder)) :
    Step.moves (xs ++ ys) = Step.moves xs ++ Step.moves ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [Step.moves, ih]

/-- A successful run of a straight-line flow from `s` to `s'`. -/
inductive Trace (bal : Balances σ Tok Holder) : List (Step Tok Holder) → σ → σ → Prop where
  | nil (s : σ) : Trace bal [] s s
  | move {m : Move Tok Holder} {s s₁ s₂ : σ} {rest : List (Step Tok Holder)} :
      MoveEffect bal m s s₁ → Trace bal rest s₁ s₂ → Trace bal (.move m :: rest) s s₂
  | frame {s s₁ s₂ : σ} {rest : List (Step Tok Holder)} :
      Frame bal s s₁ → Trace bal rest s₁ s₂ → Trace bal (.frame :: rest) s s₂

/-- Along a trace, every balance changes by exactly the net amount moved. -/
theorem Trace.balance {bal : Balances σ Tok Holder} {steps : List (Step Tok Holder)} {s s' : σ}
    (hTr : Trace bal steps s s') (t : Tok) (h : Holder) :
    bal s' t h = bal s t h + custodyDelta (Step.moves steps) t h := by
  induction hTr with
  | nil => simp [Step.moves]
  | move hm _ ih => rw [ih, hm t h]; simp [Step.moves]; omega
  | frame hf _ ih => rw [ih, hf t h]; simp [Step.moves]

theorem Trace.append {bal : Balances σ Tok Holder} {xs ys : List (Step Tok Holder)} {s s₁ s₂ : σ}
    (h₁ : Trace bal xs s s₁) (h₂ : Trace bal ys s₁ s₂) : Trace bal (xs ++ ys) s s₂ := by
  induction h₁ with
  | nil => exact h₂
  | move hm _ ih => exact .move hm (ih h₂)
  | frame hf _ ih => exact .frame hf (ih h₂)

theorem Trace.single_move {bal : Balances σ Tok Holder} {m : Move Tok Holder} {s s' : σ}
    (h : MoveEffect bal m s s') : Trace bal [.move m] s s' := .move h (.nil s')

theorem Trace.single_frame {bal : Balances σ Tok Holder} {s s' : σ}
    (h : Frame bal s s') : Trace bal [.frame] s s' := .frame h (.nil s')

/-! ## Record tracks custody -/

/-- Between `s` and `s'`, the record's change for token `t` equals the pool's custody change. -/
def TracksCustody (rec : σ → Tok → Int) (bal : Balances σ Tok Holder) (pool : Holder) (t : Tok)
    (s s' : σ) : Prop :=
  rec s' t - rec s t = bal s' t pool - bal s t pool

/-- Settle tracking from the record's own delta: it must equal the net amount moved. -/
theorem tracksCustody_of_trace {rec : σ → Tok → Int} {bal : Balances σ Tok Holder} {pool : Holder}
    {t : Tok} {steps : List (Step Tok Holder)} {s s' : σ} (hTr : Trace bal steps s s')
    (hRec : rec s' t = rec s t + custodyDelta (Step.moves steps) t pool) :
    TracksCustody rec bal pool t s s' := by
  unfold TracksCustody; rw [hRec, hTr.balance t pool]; omega

/-- Tracking fails exactly when the record's delta differs from the net amount moved. -/
theorem tracksCustody_iff_of_trace {rec : σ → Tok → Int} {bal : Balances σ Tok Holder}
    {pool : Holder} {t : Tok} {steps : List (Step Tok Holder)} {s s' : σ}
    (hTr : Trace bal steps s s') :
    TracksCustody rec bal pool t s s' ↔
      rec s' t - rec s t = custodyDelta (Step.moves steps) t pool := by
  unfold TracksCustody; rw [hTr.balance t pool]; constructor <;> intro h <;> omega

omit [DecidableEq Tok] [DecidableEq Holder] in
theorem TracksCustody.trans {rec : σ → Tok → Int} {bal : Balances σ Tok Holder} {pool : Holder}
    {t : Tok} {s₁ s₂ s₃ : σ} (h₁ : TracksCustody rec bal pool t s₁ s₂)
    (h₂ : TracksCustody rec bal pool t s₂ s₃) : TracksCustody rec bal pool t s₁ s₃ := by
  unfold TracksCustody at *; omega

omit [DecidableEq Tok] [DecidableEq Holder] in
/-- `record = custody` is preserved by any tracking step. -/
theorem reconciled_preserved {rec : σ → Tok → Int} {bal : Balances σ Tok Holder} {pool : Holder}
    {t : Tok} {s s' : σ} (hInv : rec s t = bal s t pool) (hTrack : TracksCustody rec bal pool t s s') :
    rec s' t = bal s' t pool := by
  unfold TracksCustody at hTrack; omega

omit [DecidableEq Tok] [DecidableEq Holder] in
/-- `record ≤ custody` (custody may also hold donations) is preserved when the record grows by at
most the custody change. -/
theorem covered_preserved {rec : σ → Tok → Int} {bal : Balances σ Tok Holder} {pool : Holder}
    {t : Tok} {s s' : σ} (hInv : rec s t ≤ bal s t pool)
    (hStep : rec s' t - rec s t ≤ bal s' t pool - bal s t pool) :
    rec s' t ≤ bal s' t pool := by
  omega

/-! ## Swap shape: aliasing and the stale overwrite -/

/-- A swap: `a` of `tIn` from `user` to `pool`, then `b` of `tOut` from `pool` to `user`. -/
def swapMoves (tIn tOut : Tok) (user pool : Holder) (a b : Int) : List (Move Tok Holder) :=
  [⟨tIn, user, pool, a⟩, ⟨tOut, pool, user, b⟩]

theorem custodyDelta_swap (tIn tOut t : Tok) {user pool : Holder} (hUser : user ≠ pool) (a b : Int) :
    custodyDelta (swapMoves tIn tOut user pool a b) t pool =
      (if tIn = t then a else 0) - (if tOut = t then b else 0) := by
  simp [swapMoves, Move.delta, hUser]
  split_ifs <;> omega

/-- Aliasing: with the same token on both sides, the pool's custody changes by `a - b`. -/
theorem custodyDelta_swap_aliased (t : Tok) {user pool : Holder} (hUser : user ≠ pool) (a b : Int) :
    custodyDelta (swapMoves t t user pool a b) t pool = a - b := by
  rw [custodyDelta_swap t t t hUser]; simp

/-- Reserve update reading both reserves before writing either. -/
def staleSwapUpdate (r : Tok → Int) (tIn tOut : Tok) (a b : Int) : Tok → Int :=
  Function.update (Function.update r tIn (r tIn + a)) tOut (r tOut - b)

/-- Reserve update reading each reserve right before writing it. -/
def freshSwapUpdate (r : Tok → Int) (tIn tOut : Tok) (a b : Int) : Tok → Int :=
  let r₁ := Function.update r tIn (r tIn + a)
  Function.update r₁ tOut (r₁ tOut - b)

theorem freshSwapUpdate_delta (r : Tok → Int) (tIn tOut t : Tok) (a b : Int) :
    freshSwapUpdate r tIn tOut a b t - r t =
      (if tIn = t then a else 0) - (if tOut = t then b else 0) := by
  unfold freshSwapUpdate
  by_cases hOut : t = tOut
  · subst hOut
    by_cases hIn : t = tIn
    · subst hIn; simp; omega
    · simp [Function.update, hIn, Ne.symm hIn]
  · by_cases hIn : t = tIn
    · subst hIn; simp [Function.update, hOut, Ne.symm hOut]
    · simp [Function.update, hIn, hOut, Ne.symm hIn, Ne.symm hOut]

/-- With distinct tokens, reading first is harmless. -/
theorem staleSwapUpdate_eq_fresh (r : Tok → Int) {tIn tOut : Tok} (hNe : tIn ≠ tOut) (a b : Int) :
    staleSwapUpdate r tIn tOut a b = freshSwapUpdate r tIn tOut a b := by
  simp [staleSwapUpdate, freshSwapUpdate, Function.update, Ne.symm hNe]

/-- With the same token on both sides, the second write overwrites the credit. -/
theorem staleSwapUpdate_aliased (r : Tok → Int) (t : Tok) (a b : Int) :
    staleSwapUpdate r t t a b t - r t = -b := by
  simp [staleSwapUpdate]

/-- The fresh update matches the custody change of the swap, aliased or not. -/
theorem freshSwapUpdate_tracks (r : Tok → Int) (tIn tOut t : Tok) {user pool : Holder}
    (hUser : user ≠ pool) (a b : Int) :
    freshSwapUpdate r tIn tOut a b t - r t = custodyDelta (swapMoves tIn tOut user pool a b) t pool := by
  rw [freshSwapUpdate_delta, custodyDelta_swap tIn tOut t hUser]

/-- Counterexample shape: the stale update under aliasing with a non-zero inbound amount differs
from the custody change, so no flow running it can track custody. -/
theorem staleSwapUpdate_breaks_tracking (r : Tok → Int) (t : Tok) {user pool : Holder}
    (hUser : user ≠ pool) {a : Int} (ha : a ≠ 0) (b : Int) :
    staleSwapUpdate r t t a b t - r t ≠ custodyDelta (swapMoves t t user pool a b) t pool := by
  rw [staleSwapUpdate_aliased, custodyDelta_swap_aliased t hUser]; omega

/-- The same statement for a flow: if a trace performs the swap moves (plus frame steps) and the
record ends at the stale update, the record does not track custody. -/
theorem stale_flow_not_tracking {rec : σ → Tok → Int} {bal : Balances σ Tok Holder}
    {pool user : Holder} {t : Tok} {steps : List (Step Tok Holder)} {s s' : σ} {a b : Int}
    (hUser : user ≠ pool) (ha : a ≠ 0) (hTr : Trace bal steps s s')
    (hMoves : Step.moves steps = swapMoves t t user pool a b)
    (hRec : rec s' t = staleSwapUpdate (rec s) t t a b t) :
    ¬ TracksCustody rec bal pool t s s' := by
  rw [tracksCustody_iff_of_trace hTr, hMoves, hRec]
  exact staleSwapUpdate_breaks_tracking (rec s) t hUser ha b

/-- Concrete instance: a pool (holder 1) with reserve 100 of token 0 swaps 5 in for 3 out of the
same token. Custody grows by 2, the stale update records -3, the fresh update records +2. -/
example :
    custodyDelta (swapMoves (Tok := Nat) (Holder := Nat) 0 0 7 1 5 3) 0 1 = 2 ∧
      staleSwapUpdate (fun _ => (100 : Int)) (0 : Nat) 0 5 3 0 - 100 = -3 ∧
      freshSwapUpdate (fun _ => (100 : Int)) (0 : Nat) 0 5 3 0 - 100 = 2 := by
  refine ⟨by decide, ?_, ?_⟩ <;> simp [staleSwapUpdate, freshSwapUpdate]

end SorobanLeanAeneas.Custody
