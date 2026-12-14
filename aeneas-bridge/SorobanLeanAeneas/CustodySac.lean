import SorobanLean.OpenZeppelin.FungibleToken
import SorobanLeanAeneas.Custody
import SorobanLeanAeneas.CrossContract

/-! # Custody tracking over SAC and OpenZeppelin FungibleToken

Instances of `Custody` for the token models:

* SAC through cross-contract calls from a contract (`EnvState`, holders are contracts):
  `sacTransferOn` (`token::Client::transfer`) and `sacTransferFromOn` (`transfer_from`) are moves;
  `sacBalanceOn` (`balance`) returns the custody amount and moves nothing.
* OpenZeppelin `FungibleToken.transfer` / `transferFrom` (`LedgerState.State`, holders are
  addresses) are moves; `FungibleToken.balance` reads `balOf`.
* A pool's own persistent writes whose key is not a SAC balance key move nothing
  (`storageSetOn_frame`).

The fixture is a two-token swap. It credits a reserve record by `+a` for the inbound token and
`-b` for the outbound one. The read-after-write version tracks custody for every token, including
when both tokens are the same (`swapFresh_tracks`). The version that reads both reserves before
writing fails to track exactly under aliasing (`swapStale_not_tracking`).
-/

namespace SorobanLeanAeneas.CustodySac

open Aeneas Aeneas.Std Result
open SorobanLean.Host
open SorobanLean.SDK
open SorobanLeanAeneas.HostBridge
open SorobanLeanAeneas.SacConservation
open SorobanLeanAeneas.CrossContract
open SorobanLeanAeneas.ResultLemmas
open SorobanLeanAeneas.Custody

/-! ## SAC through cross-contract calls -/

/-- SAC contract balances, by token contract and holder contract. -/
def sacBal : Balances EnvState Auth.ContractId Auth.ContractId :=
  fun e t h => sacBalOf t e.state.store h

private theorem delta_of_effect {tok src dst p : Auth.ContractId} {amt pre post : Int}
    (hSame : src = dst → post = pre)
    (hSrc : src ≠ dst → p = src → post = pre - amt)
    (hDst : src ≠ dst → p = dst → post = pre + amt)
    (hOther : src ≠ dst → p ≠ src → p ≠ dst → post = pre) :
    post = pre + (Move.mk tok src dst amt).delta tok p := by
  unfold Move.delta
  by_cases hsd : src = dst
  · subst hsd; simp [hSame rfl]
  · by_cases hps : p = src
    · subst hps; simp [Ne.symm hsd, hSrc hsd rfl]; omega
    · by_cases hpd : p = dst
      · subst hpd; simp [Ne.symm hps, hDst hsd rfl]
      · simp [Ne.symm hps, Ne.symm hpd, hOther hsd hps hpd]

/-- `token::Client::new(&e, &tok).transfer(a, b, amt)` between contracts is a move. -/
theorem sacTransferOn_moveEffect {env next : EnvState} {tok a b : Auth.ContractId} {amt : Int}
    (h : sacTransferOn env tok (.contract a) (.contract b) amt = ok next) :
    MoveEffect sacBal ⟨tok, a, b, amt⟩ env next := by
  intro t p
  by_cases ht : tok = t
  · subst ht
    obtain ⟨_, hSame, hDiff⟩ := sacTransferOn_balance_effect h
    exact delta_of_effect (fun hab => hSame hab p)
      (fun hab hp => hp ▸ (hDiff hab).1) (fun hab hp => hp ▸ (hDiff hab).2.1)
      (fun hab h1 h2 => (hDiff hab).2.2 p h1 h2)
  · simp only [sacBal, Move.delta, ht, ↓reduceIte, Int.add_zero]
    exact sacTransferOn_preserves_other_token (Ne.symm ht) h p

/-- `token::Client::transfer_from(spender, owner, dest, amt)` invoked on `tokenId`. -/
def sacTransferFromOn (env : EnvState) (tokenId : Auth.ContractId)
    (spender owner dest : StellarAsset.Address) (amt : Int) : Result EnvState := do
  let tokenCtx := withContractCtx env.ctx tokenId
  let res ← HostBridge.invokeContract env tokenId "transfer_from"
    [spender.value, owner.value, dest.value, StellarAsset.intValue amt]
    (LedgerState.liftExcept fun st =>
      (StellarAsset.transferFrom tokenCtx st spender owner dest amt).map (.void, ·))
  ok res.2

theorem sacTransferFromOn_elim {env next : EnvState} {tokenId : Auth.ContractId}
    {spender owner dest : StellarAsset.Address} {amt : Int}
    (h : sacTransferFromOn env tokenId spender owner dest amt = ok next) :
    next.ctx = env.ctx ∧
    ∃ childSt,
      StellarAsset.transferFrom (withContractCtx env.ctx tokenId)
        (LedgerState.pushAuthFrame ⟨tokenId, "transfer_from",
          [spender.value, owner.value, dest.value, StellarAsset.intValue amt]⟩ env.state)
        spender owner dest amt = .ok childSt ∧
      next.state.store = childSt.store := by
  unfold sacTransferFromOn at h
  obtain ⟨⟨_, mid⟩, hInv, hRet⟩ := result_bind_ok h
  simp only [ok.injEq] at hRet
  subst next
  obtain ⟨childSt, _, hRun, rfl⟩ := HostBridge.invokeContract_elim hInv
  dsimp only [ExceptT.run, LedgerState.liftExcept] at hRun
  cases hT : StellarAsset.transferFrom (withContractCtx env.ctx tokenId)
      (LedgerState.pushAuthFrame ⟨tokenId, "transfer_from",
        [spender.value, owner.value, dest.value, StellarAsset.intValue amt]⟩ env.state)
      spender owner dest amt with
  | error => simp only [hT, Except.map] at hRun; cases (Prod.mk.inj hRun).1
  | ok st =>
    simp only [hT, Except.map] at hRun
    have hCh : st = childSt := (Prod.mk.inj hRun).2
    subst hCh
    exact ⟨rfl, st, rfl, rfl⟩

/-- `transfer_from` between contracts is a move from the owner to the destination. -/
theorem sacTransferFromOn_moveEffect {env next : EnvState} {tok : Auth.ContractId}
    {spender : StellarAsset.Address} {o b : Auth.ContractId} {amt : Int}
    (h : sacTransferFromOn env tok spender (.contract o) (.contract b) amt = ok next) :
    MoveEffect sacBal ⟨tok, o, b, amt⟩ env next := by
  obtain ⟨_, childSt, hT, hSt⟩ := sacTransferFromOn_elim h
  have hPush : ∀ q, sacBalOf tok (LedgerState.pushAuthFrame ⟨tok, "transfer_from",
      [spender.value, (StellarAsset.Address.contract o).value,
        (StellarAsset.Address.contract b).value, StellarAsset.intValue amt]⟩ env.state).store q =
      sacBalOf tok env.state.store q := fun _ => rfl
  intro t p
  by_cases ht : tok = t
  · subst ht
    obtain ⟨_, hSame, hDiff⟩ := stellarTransferFrom_contract_balance_effect hT
    simp only [withContractCtx, LedgerState.Context.contractId] at hSame hDiff
    simp only [sacBal, hSt]
    exact delta_of_effect (fun hob => (hSame hob p).trans (hPush p))
      (fun hob hp => hp ▸ ((hDiff hob).1.trans (by rw [hPush])))
      (fun hob hp => hp ▸ ((hDiff hob).2.1.trans (by rw [hPush])))
      (fun hob h1 h2 => ((hDiff hob).2.2 p h1 h2).trans (hPush p))
  · simp only [sacBal, Move.delta, ht, ↓reduceIte, Int.add_zero, hSt]
    apply sacBalOf_eq_of_slot_eq
    exact stellarTransferFrom_preserves_persistent_other_slots hT _ (by simp)
      (fun q hEq => ht (by simpa [withContractCtx, Storage.Context.slot] using
        (congrArg Storage.Slot.contract hEq).symm))

/-- `token::Client::balance(who)` invoked on `tokenId`. -/
def sacBalanceOn (env : EnvState) (tokenId who : Auth.ContractId) : Result (Int × EnvState) := do
  let (v, e) ← HostBridge.tokenBalance (withContractEnv env tokenId) (.contract who)
  ok (v, { env with state := e.state })

/-- A balance query returns the custody amount and moves nothing. -/
theorem sacBalanceOn_spec {env next : EnvState} {tok who : Auth.ContractId} {v : Int}
    (h : sacBalanceOn env tok who = ok (v, next)) :
    v = sacBal env tok who ∧ Frame sacBal env next ∧ next.ctx = env.ctx := by
  unfold sacBalanceOn at h
  obtain ⟨⟨v', e⟩, hTok, hRet⟩ := result_bind_ok h
  simp at hRet
  obtain ⟨rfl, rfl⟩ := hRet
  obtain ⟨opt, hRead, hVal, _⟩ := tokenBalance_reads_contract_fresh hTok
  have hBal := sacBalOf_eq_of_read hRead
  obtain ⟨st, hB, rfl⟩ := HostBridge.liftHost_val_env_ok hTok
  refine ⟨?_, fun t p => ?_, rfl⟩
  · rw [hVal, ← hBal]; rfl
  · have hv := StellarAsset.balance_preserves_valueAt hB ⟨t, .persistent, SacContractBalance.key p⟩
    change sacBalOf t st.store p = sacBalOf t env.state.store p
    unfold sacBalOf
    rw [hv]; rfl

/-- A pool write to a key that is not a SAC balance key moves nothing. -/
theorem storageSetOn_frame {Key Value DecodeError : Type} {env next : EnvState}
    {cid : Auth.ContractId} {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError}
    {k : Key} {v : Value} (hKey : ∀ h, codec.encodeKey k ≠ SacContractBalance.key h)
    (hSet : storageSetOn env cid codec k v = ok next) : Frame sacBal env next := by
  intro t p
  apply sacBalOf_eq_of_slot_eq
  exact storageSetOn_preserves_other_slots hSet _ (fun hEq =>
    hKey p (congrArg Storage.Slot.key hEq).symm)

/-! ## OpenZeppelin FungibleToken -/

open SorobanLean.OpenZeppelin in
/-- OpenZeppelin FungibleToken balances, by token contract and holder address. -/
def ozBal : Balances LedgerState.State Auth.ContractId StellarAsset.Address :=
  fun st t h => FungibleToken.balOf t st.store h

open SorobanLean.OpenZeppelin in
private theorem oz_other_contract_slot {ctx : LedgerState.Context} {t : Auth.ContractId}
    (ht : ctx.contractId ≠ t) (h a : StellarAsset.Address) :
    (⟨t, .persistent, FungibleToken.balanceKey h⟩ : Storage.Slot Auth.ContractId RuntimeVal) ≠
      ctx.storage.slot .persistent (FungibleToken.balanceKey a) := fun hEq =>
  ht (by simpa [Storage.Context.slot, LedgerState.Context.contractId] using
    (congrArg Storage.Slot.contract hEq).symm)

open SorobanLean.OpenZeppelin in
/-- OpenZeppelin `transfer` is a move of the calling token contract. -/
theorem ozTransfer_moveEffect {ctx : LedgerState.Context} {st next : LedgerState.State}
    {f g : StellarAsset.Address} {amt : Int} {mux : Option (BitVec 64)}
    (h : FungibleToken.transfer ctx st f g amt mux = .ok next) :
    MoveEffect ozBal ⟨ctx.contractId, f, g, amt⟩ st next := by
  intro t p
  by_cases ht : ctx.contractId = t
  · subst ht
    obtain ⟨_, _, hDiff, hSame, hOther, _⟩ := FungibleToken.transfer_conserves_pair_and_totalSupply h
    unfold Move.delta
    by_cases hft : f = g
    · subst hft
      by_cases hp : f = p
      · subst hp; simp [ozBal, hSame rfl]
      · simp [ozBal, hp, hOther p (Ne.symm hp) (Ne.symm hp)]
    · by_cases hpf : p = f
      · subst hpf; simp [ozBal, Ne.symm hft, (hDiff hft).1]; omega
      · by_cases hpt : p = g
        · subst hpt; simp [ozBal, Ne.symm hpf, (hDiff hft).2.1]
        · simp [ozBal, Ne.symm hpf, Ne.symm hpt, hOther p hpf hpt]
  · simp only [ozBal, Move.delta, ht, ↓reduceIte, Int.add_zero]
    unfold FungibleToken.transfer at h
    obtain ⟨authed, hAuth, h⟩ := successfulBind h
    obtain ⟨updated, hUpd, hDone⟩ := successfulBind h
    cases hDone
    obtain ⟨_, _, _, _, _, hSlots⟩ := FungibleToken.updateBalances_transfer_effect hUpd
    apply FungibleToken.balOf_congr
    rw [hSlots _ (oz_other_contract_slot ht p f) (oz_other_contract_slot ht p g)]
    exact LedgerState.authorizeAddress_preserves_non_nonce_slots hAuth _ fun k hEq => by
      have hDur := congrArg Storage.Slot.durability hEq
      simp [LedgerState.nonceSlot_durability] at hDur

open SorobanLean.OpenZeppelin in
/-- OpenZeppelin `transfer_from` (finite allowance) is a move from the owner. -/
theorem ozTransferFrom_moveEffect {ctx : LedgerState.Context} {st next : LedgerState.State}
    {spender f g : StellarAsset.Address} {amt : Int}
    (h : FungibleToken.transferFrom ctx st spender f g amt false = .ok next) :
    MoveEffect ozBal ⟨ctx.contractId, f, g, amt⟩ st next := by
  intro t p
  by_cases ht : ctx.contractId = t
  · subst ht
    obtain ⟨_, _, _, hDiff, hSame, hOther, _⟩ :=
      FungibleToken.transferFrom_deducts_allowance_and_conserves_supply h
    unfold Move.delta
    by_cases hft : f = g
    · subst hft
      by_cases hp : f = p
      · subst hp; simp [ozBal, hSame rfl]
      · simp [ozBal, hp, hOther p (Ne.symm hp) (Ne.symm hp)]
    · by_cases hpf : p = f
      · subst hpf; simp [ozBal, Ne.symm hft, (hDiff hft).1]; omega
      · by_cases hpt : p = g
        · subst hpt; simp [ozBal, Ne.symm hpf, (hDiff hft).2.1]
        · simp [ozBal, Ne.symm hpf, Ne.symm hpt, hOther p hpf hpt]
  · simp only [ozBal, Move.delta, ht, ↓reduceIte, Int.add_zero]
    unfold FungibleToken.transferFrom at h
    obtain ⟨authed, hAuth, h⟩ := successfulBind h
    obtain ⟨spent, hSpend, h⟩ := successfulBind h
    obtain ⟨updated, hUpd, hDone⟩ := successfulBind h
    cases hDone
    obtain ⟨_, _, _, _, _, hSlots⟩ := FungibleToken.updateBalances_transfer_effect hUpd
    obtain ⟨_, _, _, hSpendSlots⟩ := FungibleToken.spendAllowance_default_effect hSpend
    apply FungibleToken.balOf_congr
    rw [hSlots _ (oz_other_contract_slot ht p f) (oz_other_contract_slot ht p g),
      hSpendSlots _ (fun hEq => by
        have hDur := congrArg Storage.Slot.durability hEq
        simp [Storage.Context.slot] at hDur)]
    exact LedgerState.authorizeAddress_preserves_non_nonce_slots hAuth _ fun k hEq => by
      have hDur := congrArg Storage.Slot.durability hEq
      simp [LedgerState.nonceSlot_durability] at hDur

open SorobanLean.OpenZeppelin in
/-- OpenZeppelin `balance` reads the custody amount (and changes no state). -/
theorem ozBalance_spec {ctx : LedgerState.Context} {st : LedgerState.State}
    {who : StellarAsset.Address} {v : Int} (h : FungibleToken.balance ctx st who = .ok v) :
    v = ozBal st ctx.contractId who :=
  FungibleToken.balance_ok_eq_balOf h

/-! ## Fixture: a two-token swap with a reserve record -/

/-- The pool's reserve record key for token `t`. -/
def reserveKey (t : Auth.ContractId) : RuntimeVal :=
  .vector [.symbol "Reserve".toUTF8, .contractAddress t]

def reserveCodec : Storage.Codec Auth.ContractId RuntimeVal Int RuntimeVal HostError where
  encodeKey := reserveKey
  encodeValue := StellarAsset.intValue
  decodeValue := SacContractBalance.decodeSigned128

/-- The recorded reserve of `t` (zero when absent or undecodable). -/
def reserveOf (pool : Auth.ContractId) (e : EnvState) (t : Auth.ContractId) : Int :=
  match Storage.valueAt e.state.store ⟨pool, .persistent, reserveKey t⟩ with
  | some raw =>
    match SacContractBalance.decodeSigned128 raw with
    | .ok v => v
    | .error _ => 0
  | none => 0

theorem reserveKey_ne_sacKey (t h : Auth.ContractId) : reserveKey t ≠ SacContractBalance.key h := by
  simp only [reserveKey, SacContractBalance.key, ne_eq, RuntimeVal.vector.injEq, List.cons.injEq,
    RuntimeVal.symbol.injEq, String.toUTF8, String.toByteArray_inj]
  exact fun hc => absurd hc.1 (by decide)

theorem reserveKey_injective {t u : Auth.ContractId} (h : reserveKey t = reserveKey u) : t = u := by
  simpa [reserveKey] using h

private theorem reserveOf_congr {pool : Auth.ContractId} {e e' : EnvState} {t : Auth.ContractId}
    (h : e'.state.store ⟨pool, .persistent, reserveKey t⟩ = e.state.store ⟨pool, .persistent, reserveKey t⟩) :
    reserveOf pool e' t = reserveOf pool e t := by
  simp [reserveOf, Storage.valueAt, h]

/-- SAC transfers leave the reserve record unchanged. -/
theorem reserveOf_after_sacTransferOn {env next : EnvState} {pool tok : Auth.ContractId}
    {a b : StellarAsset.Address} {amt : Int} (h : sacTransferOn env tok a b amt = ok next)
    (t : Auth.ContractId) : reserveOf pool next t = reserveOf pool env t :=
  reserveOf_congr (sacTransferOn_preserves_non_sac_slots h _ (by simp) fun owner hEq =>
    reserveKey_ne_sacKey t owner (congrArg Storage.Slot.key hEq))

theorem reserveOf_after_set {env next : EnvState} {pool t u : Auth.ContractId} {v : Int}
    (hFits : SacContractBalance.Fits v)
    (h : storageSetOn env pool reserveCodec u v = ok next) :
    reserveOf pool next t = if u = t then v else reserveOf pool env t := by
  by_cases hut : u = t
  · subst hut
    have hv := storageSetOn_writes_value h
    simp only [reserveOf, reserveCodec] at hv ⊢
    rw [hv]
    have := SorobanLean.OpenZeppelin.FungibleToken.decodeSigned128_encodeI128 v hFits
    simp only [SorobanLean.OpenZeppelin.FungibleToken.encodeI128] at this
    simp [this]
  · simp only [hut, ↓reduceIte]
    exact reserveOf_congr (storageSetOn_preserves_other_slots h _ fun hEq =>
      hut (reserveKey_injective (congrArg Storage.Slot.key hEq)).symm)

/-- Swap with read-after-write reserve updates. -/
def swapFresh (pool user tIn tOut : Auth.ContractId) (a b : Int) (env : EnvState) :
    Result EnvState := do
  let e1 ← sacTransferOn env tIn (.contract user) (.contract pool) a
  let e2 ← sacTransferOn e1 tOut (.contract pool) (.contract user) b
  let e3 ← storageSetOn e2 pool reserveCodec tIn (reserveOf pool e2 tIn + a)
  let e4 ← storageSetOn e3 pool reserveCodec tOut (reserveOf pool e3 tOut - b)
  ok e4

/-- Swap that reads both reserves before writing either. -/
def swapStale (pool user tIn tOut : Auth.ContractId) (a b : Int) (env : EnvState) :
    Result EnvState := do
  let rIn := reserveOf pool env tIn
  let rOut := reserveOf pool env tOut
  let e1 ← sacTransferOn env tIn (.contract user) (.contract pool) a
  let e2 ← sacTransferOn e1 tOut (.contract pool) (.contract user) b
  let e3 ← storageSetOn e2 pool reserveCodec tIn (rIn + a)
  let e4 ← storageSetOn e3 pool reserveCodec tOut (rOut - b)
  ok e4

/-- The swap's trace: two moves, then two record writes that move nothing. -/
private theorem swap_trace {pool user tIn tOut : Auth.ContractId} {a b vIn vOut : Int}
    {env e1 e2 e3 e4 : EnvState}
    (h1 : sacTransferOn env tIn (.contract user) (.contract pool) a = ok e1)
    (h2 : sacTransferOn e1 tOut (.contract pool) (.contract user) b = ok e2)
    (h3 : storageSetOn e2 pool reserveCodec tIn vIn = ok e3)
    (h4 : storageSetOn e3 pool reserveCodec tOut vOut = ok e4) :
    Trace sacBal [.move ⟨tIn, user, pool, a⟩, .move ⟨tOut, pool, user, b⟩, .frame, .frame] env e4 :=
  .move (sacTransferOn_moveEffect h1) <| .move (sacTransferOn_moveEffect h2) <|
    .frame (storageSetOn_frame (reserveKey_ne_sacKey tIn) h3) <|
    .frame (storageSetOn_frame (reserveKey_ne_sacKey tOut) h4) (.nil e4)

private theorem swap_moves (tIn tOut user pool : Auth.ContractId) (a b : Int) :
    Step.moves [.move ⟨tIn, user, pool, a⟩, .move ⟨tOut, pool, user, b⟩, .frame, .frame] =
      swapMoves tIn tOut user pool a b := rfl

/-- The read-after-write swap keeps the reserve record tracking custody for every token,
including when the inbound and outbound tokens are the same. -/
theorem swapFresh_tracks {pool user tIn tOut : Auth.ContractId} {a b : Int} {env next : EnvState}
    (hUser : user ≠ pool)
    (hFitsIn : SacContractBalance.Fits (reserveOf pool env tIn + a))
    (hFitsOut : SacContractBalance.Fits (freshSwapUpdate (reserveOf pool env) tIn tOut a b tOut))
    (h : swapFresh pool user tIn tOut a b env = ok next) (t : Auth.ContractId) :
    TracksCustody (reserveOf pool) sacBal pool t env next := by
  unfold swapFresh at h
  obtain ⟨e1, h1, h⟩ := result_bind_ok h
  obtain ⟨e2, h2, h⟩ := result_bind_ok h
  obtain ⟨e3, h3, h⟩ := result_bind_ok h
  obtain ⟨e4, h4, h⟩ := result_bind_ok h
  simp only [ok.injEq] at h; subst h
  have hR2 : ∀ u, reserveOf pool e2 u = reserveOf pool env u := fun u => by
    rw [reserveOf_after_sacTransferOn h2, reserveOf_after_sacTransferOn h1]
  rw [hR2] at h3
  have hR3 := fun u => reserveOf_after_set (t := u) hFitsIn h3
  have hOutVal : reserveOf pool e3 tOut - b = freshSwapUpdate (reserveOf pool env) tIn tOut a b tOut := by
    rw [hR3 tOut]; simp only [freshSwapUpdate, Function.update_self]
    by_cases hio : tIn = tOut
    · subst hio; simp
    · simp [hio, Ne.symm hio, Function.update, hR2]
  rw [hOutVal] at h4
  have hR4 := fun u => reserveOf_after_set (t := u) hFitsOut h4
  apply tracksCustody_of_trace (swap_trace h1 h2 h3 h4)
  rw [swap_moves, ← freshSwapUpdate_tracks (reserveOf pool env) tIn tOut t hUser a b, hR4 t, hR3 t]
  unfold freshSwapUpdate
  by_cases hot : tOut = t
  · subst hot; simp
  · by_cases hit : tIn = t
    · subst hit; simp [hot, Function.update, Ne.symm hot]
    · simp [hot, hit, Function.update, Ne.symm hot, Ne.symm hit, hR2]

/-- The stale swap breaks tracking under aliasing: with the same token on both sides and a
non-zero inbound amount, the reserve record no longer tracks custody. -/
theorem swapStale_not_tracking {pool user t : Auth.ContractId} {a b : Int} {env next : EnvState}
    (hUser : user ≠ pool) (ha : a ≠ 0)
    (hFitsOut : SacContractBalance.Fits (reserveOf pool env t - b))
    (h : swapStale pool user t t a b env = ok next) :
    ¬ TracksCustody (reserveOf pool) sacBal pool t env next := by
  unfold swapStale at h
  obtain ⟨e1, h1, h⟩ := result_bind_ok h
  obtain ⟨e2, h2, h⟩ := result_bind_ok h
  obtain ⟨e3, h3, h⟩ := result_bind_ok h
  obtain ⟨e4, h4, h⟩ := result_bind_ok h
  simp only [ok.injEq] at h; subst h
  apply stale_flow_not_tracking hUser ha (swap_trace h1 h2 h3 h4) (swap_moves t t user pool a b)
  rw [reserveOf_after_set hFitsOut h4]
  simp [staleSwapUpdate]

/-- With distinct tokens, the stale swap tracks custody too. -/
theorem swapStale_tracks_of_distinct {pool user tIn tOut : Auth.ContractId} {a b : Int}
    {env next : EnvState} (hUser : user ≠ pool) (hDistinct : tIn ≠ tOut)
    (hFitsIn : SacContractBalance.Fits (reserveOf pool env tIn + a))
    (hFitsOut : SacContractBalance.Fits (reserveOf pool env tOut - b))
    (h : swapStale pool user tIn tOut a b env = ok next) (t : Auth.ContractId) :
    TracksCustody (reserveOf pool) sacBal pool t env next := by
  unfold swapStale at h
  obtain ⟨e1, h1, h⟩ := result_bind_ok h
  obtain ⟨e2, h2, h⟩ := result_bind_ok h
  obtain ⟨e3, h3, h⟩ := result_bind_ok h
  obtain ⟨e4, h4, h⟩ := result_bind_ok h
  simp only [ok.injEq] at h; subst h
  have hR2 : ∀ u, reserveOf pool e2 u = reserveOf pool env u := fun u => by
    rw [reserveOf_after_sacTransferOn h2, reserveOf_after_sacTransferOn h1]
  apply tracksCustody_of_trace (swap_trace h1 h2 h3 h4)
  rw [swap_moves, ← freshSwapUpdate_tracks (reserveOf pool env) tIn tOut t hUser a b,
    ← staleSwapUpdate_eq_fresh _ hDistinct, reserveOf_after_set hFitsOut h4,
    reserveOf_after_set hFitsIn h3, hR2]
  unfold staleSwapUpdate
  by_cases hot : tOut = t
  · subst hot; simp; omega
  · by_cases hit : tIn = t
    · subst hit; simp [hot, Function.update, Ne.symm hot]
    · simp [hot, hit, Function.update, Ne.symm hot, Ne.symm hit]

end SorobanLeanAeneas.CustodySac
