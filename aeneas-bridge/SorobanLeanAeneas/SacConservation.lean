import SorobanLeanAeneas.HostBridge

/-! # Unified SAC Contract-Balance Conservation & Transfer Lemmas

Proves once—for every client audit importing `SorobanLeanAeneas`—that:
1. `sacBalanceVal` (`Option SacContractBalance.BalanceValue → Int`), `sacBalOf`, and
   `sumBalances` behave congruently and update cleanly on single-slot edits.
2. `StellarAsset.transfer`, `HostBridge.sacTransfer`, `StellarAsset.transferFrom`,
   and `HostBridge.tokenTransferFrom` conserve contract-to-contract token balances
   both in `SacContractBalance.read` / `sacBalanceVal` form and in `sacBalOf` /
   N-party `sumBalances` form, including self-transfer preservation.
3. `HostBridge.tokenBalance` reads the exact `SacContractBalance.read` value while
   preserving all contract balance entries and `activeFrames`.
4. `HostBridge.sacTransfer` and `HostBridge.requireAuth` preserve source auth /
   SAC contract balances respectively.
-/

namespace SorobanLeanAeneas.SacConservation

open Aeneas Aeneas.Std Result
open SorobanLean.Host
open SorobanLeanAeneas.HostBridge

/-! ## 1. Balance Projections, N-Party Sums & Slot Helpers -/

/-- Extract the signed integer amount from an `Option SacContractBalance.BalanceValue`
(`0` when the entry is absent). -/
def sacBalanceVal : Option SacContractBalance.BalanceValue → Int
  | some v => v.amount
  | none => 0

/-- Decoded SAC contract balance for `owner` on token `tokenId` directly from `LedgerState.Store`
(returns `0` when the persistent balance slot is absent). -/
def sacBalOf (tokenId : Auth.ContractId) (store : LedgerState.Store) (owner : Auth.ContractId) : Int :=
  match SorobanLean.Host.Storage.valueAt store ⟨tokenId, .persistent, SacContractBalance.key owner⟩ with
  | some raw =>
    match SacContractBalance.decode raw with
    | .ok v => v.amount
    | .error _ => 0
  | none => 0

/-- Total SAC token balance held across a list of contract parties on `tokenId`. -/
def sumBalances (tokenId : Auth.ContractId) (store : LedgerState.Store)
    (parties : List Auth.ContractId) : Int :=
  match parties with
  | [] => 0
  | p :: ps => sacBalOf tokenId store p + sumBalances tokenId store ps

theorem sumBalances_congr {tokenId : Auth.ContractId} {s₁ s₂ : LedgerState.Store}
    {parties : List Auth.ContractId}
    (h : ∀ p ∈ parties, sacBalOf tokenId s₁ p = sacBalOf tokenId s₂ p) :
    sumBalances tokenId s₁ parties = sumBalances tokenId s₂ parties := by
  induction parties with
  | nil => rfl
  | cons p ps ih =>
    simp only [sumBalances]
    rw [h p List.mem_cons_self, ih (fun q hq => h q (List.mem_cons_of_mem p hq))]

theorem sumBalances_update_single {tokenId : Auth.ContractId} {s₁ s₂ : LedgerState.Store}
    {parties : List Auth.ContractId} {target : Auth.ContractId} {delta : Int}
    (hNodup : parties.Nodup) (hIn : target ∈ parties)
    (hAt : sacBalOf tokenId s₂ target = sacBalOf tokenId s₁ target + delta)
    (hOther : ∀ p ∈ parties, p ≠ target → sacBalOf tokenId s₂ p = sacBalOf tokenId s₁ p) :
    sumBalances tokenId s₂ parties = sumBalances tokenId s₁ parties + delta := by
  induction parties with
  | nil => cases hIn
  | cons p ps ih =>
    rw [List.nodup_cons] at hNodup
    simp only [sumBalances]
    by_cases hp : p = target
    · subst hp
      have hTail : sumBalances tokenId s₂ ps = sumBalances tokenId s₁ ps :=
        sumBalances_congr fun q hq =>
          hOther q (List.mem_cons_of_mem _ hq) (fun heq => hNodup.1 (heq ▸ hq))
      rw [hAt, hTail]; omega
    · have hInTail : target ∈ ps := by
        rcases List.mem_cons.mp hIn with rfl | ht
        · exact absurd rfl hp
        · exact ht
      have hHead : sacBalOf tokenId s₂ p = sacBalOf tokenId s₁ p :=
        hOther p List.mem_cons_self hp
      have hTail := ih hNodup.2 hInTail (fun q hq hne => hOther q (List.mem_cons_of_mem _ hq) hne)
      rw [hHead, hTail]; omega

theorem sacBalOf_eq_of_slot_eq {tokenId : Auth.ContractId} {s₁ s₂ : LedgerState.Store}
    {owner : Auth.ContractId}
    (h : s₁ ⟨tokenId, .persistent, SacContractBalance.key owner⟩ =
         s₂ ⟨tokenId, .persistent, SacContractBalance.key owner⟩) :
    sacBalOf tokenId s₁ owner = sacBalOf tokenId s₂ owner := by
  simp [sacBalOf, SorobanLean.Host.Storage.valueAt, h]

theorem sacBalanceVal_eq_elim (o : Option SacContractBalance.BalanceValue) :
    sacBalanceVal o = o.elim 0 (·.amount) := by
  cases o <;> rfl

theorem sacBalOf_eq_of_read {ctx : LedgerState.StorageContext} {store : LedgerState.Store}
    {owner : Auth.ContractId} {opt : Option SacContractBalance.BalanceValue}
    (hRead : SacContractBalance.read ctx store owner = .ok opt) :
    sacBalOf ctx.currentContract store owner = sacBalanceVal opt := by
  have hVal := SacContractBalance.read_eq_ok_valueAt hRead
  have hSlot : (⟨ctx.currentContract, .persistent, SacContractBalance.key owner⟩ :
      Storage.Slot Auth.ContractId RuntimeVal) =
      ctx.slot .persistent (SacContractBalance.key owner) := rfl
  cases opt with
  | none =>
    simp only [sacBalOf, sacBalanceVal]
    rw [hSlot, hVal]
  | some v =>
    rcases hVal with ⟨raw, hAt, hDec⟩
    simp only [sacBalOf, sacBalanceVal]
    rw [hSlot, hAt]
    simp [hDec]

theorem sacSlot_ne_of_ne {a b : Auth.ContractId} (hNe : a ≠ b)
    (ctx : LedgerState.StorageContext) :
    ctx.slot .persistent (SacContractBalance.key a) ≠
      ctx.slot .persistent (SacContractBalance.key b) := by
  intro hEq
  exact hNe (SacContractBalance.key_injective (by simpa [Storage.Context.slot] using congrArg Storage.Slot.key hEq))

theorem sacRawSlot_ne_of_ne {tok a b : Auth.ContractId} (hNe : a ≠ b) :
    (⟨tok, .persistent, SacContractBalance.key a⟩ : Storage.Slot Auth.ContractId RuntimeVal) ≠
      ⟨tok, .persistent, SacContractBalance.key b⟩ := by
  intro hEq
  exact hNe (SacContractBalance.key_injective (by simpa using congrArg Storage.Slot.key hEq))

/-! ## 2. Contract Spend/Receive Effects & Conservation -/

theorem sacContract_spend_bal_effect {ctx : LedgerState.StorageContext}
    {time : Storage.LedgerTime} {store next : LedgerState.Store}
    {owner : Auth.ContractId} {amt : Int} {authReq : SacContractBalance.IssuerFlag}
    (hNonneg : 0 ≤ amt)
    (hSpend : SacContractBalance.spend ctx time store owner amt authReq = .ok next) :
    sacBalOf ctx.currentContract next owner = sacBalOf ctx.currentContract store owner - amt ∧
    ∀ other, other ≠ owner →
      sacBalOf ctx.currentContract next other = sacBalOf ctx.currentContract store other := by
  obtain ⟨_, _, hR1, hR2, _, hEqAmt, hOther⟩ := SacContractBalance.spend_bal_effect hNonneg hSpend
  refine ⟨?_, fun other hNe => sacBalOf_eq_of_slot_eq (hOther _ (sacSlot_ne_of_ne hNe ctx))⟩
  rw [sacBalOf_eq_of_read hR2, sacBalOf_eq_of_read hR1, sacBalanceVal_eq_elim, sacBalanceVal_eq_elim]
  exact hEqAmt

theorem sacContract_receive_bal_effect {ctx : LedgerState.StorageContext}
    {time : Storage.LedgerTime} {store next : LedgerState.Store}
    {owner : Auth.ContractId} {amt : Int} {authReq clawReq : SacContractBalance.IssuerFlag}
    (hRec : SacContractBalance.receive ctx time store owner amt authReq clawReq = .ok next) :
    sacBalOf ctx.currentContract next owner = sacBalOf ctx.currentContract store owner + amt ∧
    ∀ other, other ≠ owner →
      sacBalOf ctx.currentContract next other = sacBalOf ctx.currentContract store other := by
  obtain ⟨_, _, hR1, hR2, _, hEqAmt, hOther⟩ := SacContractBalance.receive_bal_effect hRec
  refine ⟨?_, fun other hNe => sacBalOf_eq_of_slot_eq (hOther _ (sacSlot_ne_of_ne hNe ctx))⟩
  rw [sacBalOf_eq_of_read hR2, sacBalOf_eq_of_read hR1, sacBalanceVal_eq_elim, sacBalanceVal_eq_elim]
  exact hEqAmt

private theorem moveBalances_contract_conserves_sum {ctx : LedgerState.Context}
    {start spent received : LedgerState.State} {fromId toId : Auth.ContractId} {amt : Int}
    {fromOpt toOpt : Option SacContractBalance.BalanceValue}
    (hNonneg : 0 ≤ amt)
    (hSpend : StellarAsset.spend ctx start (.contract fromId) amt = .ok spent)
    (hRec : StellarAsset.receive ctx spent (.contract toId) amt = .ok received)
    (hFrom : SacContractBalance.read ctx.storage start.store fromId = .ok fromOpt)
    (hTo : SacContractBalance.read ctx.storage start.store toId = .ok toOpt) :
    ∃ fromOpt' toOpt',
      SacContractBalance.read ctx.storage received.store fromId = .ok fromOpt' ∧
      SacContractBalance.read ctx.storage received.store toId = .ok toOpt' ∧
      (fromId ≠ toId →
        sacBalanceVal fromOpt' = sacBalanceVal fromOpt - amt ∧
        sacBalanceVal toOpt' = sacBalanceVal toOpt + amt) ∧
      (fromId = toId →
        sacBalanceVal fromOpt' = sacBalanceVal fromOpt ∧
        sacBalanceVal toOpt' = sacBalanceVal toOpt) ∧
      sacBalanceVal fromOpt' + sacBalanceVal toOpt' =
        sacBalanceVal fromOpt + sacBalanceVal toOpt := by
  obtain ⟨spentStore, hSpendSt, hSpEq⟩ := SacContractBalance.map_eq_ok hSpend
  obtain ⟨recStore, hRecSt, hRcEq⟩ := SacContractBalance.map_eq_ok hRec
  have hSpStore : spent.store = spentStore := by rw [← hSpEq]
  have hRecStore : received.store = recStore := by rw [← hRcEq]
  rw [hSpStore] at hRecSt
  obtain ⟨prevFrom, midFromOpt, hRFrom, hMidFrom, _, hMidFromEq, hSpOther⟩ :=
    SacContractBalance.spend_bal_effect hNonneg hSpendSt
  cases hFrom.symm.trans hRFrom
  obtain ⟨midTo, postVal, hRMidTo, hPostTo, _, hPostToEq, hRcOther⟩ :=
    SacContractBalance.receive_bal_effect hRecSt
  by_cases hSame : fromId = toId
  · subst hSame
    cases hTo.symm.trans hFrom
    cases hMidFrom.symm.trans hRMidTo
    have hEqVal : postVal.amount = sacBalanceVal fromOpt := by
      have h1 : sacBalanceVal midFromOpt = sacBalanceVal fromOpt - amt := by
        rw [sacBalanceVal_eq_elim, sacBalanceVal_eq_elim]; exact hMidFromEq
      have h2 : postVal.amount = sacBalanceVal midFromOpt + amt := by
        rw [sacBalanceVal_eq_elim]; exact hPostToEq
      omega
    exact ⟨some postVal, some postVal,
      by simpa [hRecStore] using hPostTo, by simpa [hRecStore] using hPostTo,
      fun hNe => absurd rfl hNe, fun _ => ⟨hEqVal, hEqVal⟩, by simp [sacBalanceVal, hEqVal]⟩
  · have hMidTo : SacContractBalance.read ctx.storage spentStore toId = .ok toOpt := by
      rw [SacContractBalance.read_congr_slot (hSpOther _ (sacSlot_ne_of_ne (Ne.symm hSame) ctx.storage))]
      exact hTo
    cases hMidTo.symm.trans hRMidTo
    have hPostFrom : SacContractBalance.read ctx.storage recStore fromId = .ok midFromOpt := by
      rw [SacContractBalance.read_congr_slot (hRcOther _ (sacSlot_ne_of_ne hSame ctx.storage))]
      exact hMidFrom
    have hFromVal : sacBalanceVal midFromOpt = sacBalanceVal fromOpt - amt := by
      rw [sacBalanceVal_eq_elim, sacBalanceVal_eq_elim]; exact hMidFromEq
    have hToVal : sacBalanceVal (some postVal) = sacBalanceVal toOpt + amt := by
      rw [sacBalanceVal_eq_elim (some postVal), sacBalanceVal_eq_elim]; exact hPostToEq
    exact ⟨midFromOpt, some postVal,
      by simpa [hRecStore] using hPostFrom, by simpa [hRecStore] using hPostTo,
      fun _ => ⟨hFromVal, hToVal⟩, fun hEq => absurd hEq hSame, by omega⟩

private theorem sumBalances_conserves_two {tokenId src dst : Auth.ContractId}
    {amt : Int} {sBefore sAfter : LedgerState.Store} {parties : List Auth.ContractId}
    (hNodup : parties.Nodup) (hSrc : src ∈ parties) (hDst : dst ∈ parties)
    (hSame : src = dst → ∀ p, sacBalOf tokenId sAfter p = sacBalOf tokenId sBefore p)
    (hDiff : src ≠ dst →
      sacBalOf tokenId sAfter src = sacBalOf tokenId sBefore src - amt ∧
      sacBalOf tokenId sAfter dst = sacBalOf tokenId sBefore dst + amt ∧
      ∀ p, p ≠ src → p ≠ dst → sacBalOf tokenId sAfter p = sacBalOf tokenId sBefore p) :
    sumBalances tokenId sAfter parties = sumBalances tokenId sBefore parties := by
  by_cases hEq : src = dst
  · exact sumBalances_congr fun p _ => hSame hEq p
  · obtain ⟨hSrcBal, hDstBal, hOther⟩ := hDiff hEq
    let mid : LedgerState.Store := fun slot =>
      if slot = ⟨tokenId, .persistent, SacContractBalance.key src⟩ then sAfter slot
      else sBefore slot
    have hMidSrc : sacBalOf tokenId mid src = sacBalOf tokenId sBefore src + (-amt) := by
      have h1 : sacBalOf tokenId mid src = sacBalOf tokenId sAfter src :=
        sacBalOf_eq_of_slot_eq (by simp [mid])
      rw [h1, hSrcBal]; omega
    have hMidOther : ∀ p ∈ parties, p ≠ src → sacBalOf tokenId mid p = sacBalOf tokenId sBefore p := by
      intro p _ hne
      exact sacBalOf_eq_of_slot_eq (by simp [mid, sacRawSlot_ne_of_ne hne])
    have hStep1 : sumBalances tokenId mid parties = sumBalances tokenId sBefore parties + (-amt) :=
      sumBalances_update_single hNodup hSrc hMidSrc hMidOther
    have hNextDst : sacBalOf tokenId sAfter dst = sacBalOf tokenId mid dst + amt := by
      rw [hMidOther dst hDst (Ne.symm hEq), hDstBal]
    have hNextOther : ∀ p ∈ parties, p ≠ dst → sacBalOf tokenId sAfter p = sacBalOf tokenId mid p := by
      intro p hp hne
      by_cases hps : p = src
      · subst hps; exact (sacBalOf_eq_of_slot_eq (by simp [mid])).symm
      · rw [hMidOther p hp hps, hOther p hps hne]
    have hStep2 : sumBalances tokenId sAfter parties = sumBalances tokenId mid parties + amt :=
      sumBalances_update_single hNodup hDst hNextDst hNextOther
    rw [hStep2, hStep1]; omega

private theorem moveBalances_sacBal_effect {ctx : LedgerState.Context}
    {start spent received : LedgerState.State} {src dst : Auth.ContractId} {amt : Int}
    (hNonneg : 0 ≤ amt)
    (hSpend : StellarAsset.spend ctx start (.contract src) amt = .ok spent)
    (hRec : StellarAsset.receive ctx spent (.contract dst) amt = .ok received) :
    (src = dst → ∀ p, sacBalOf ctx.contractId received.store p = sacBalOf ctx.contractId start.store p) ∧
    (src ≠ dst →
      sacBalOf ctx.contractId received.store src = sacBalOf ctx.contractId start.store src - amt ∧
      sacBalOf ctx.contractId received.store dst = sacBalOf ctx.contractId start.store dst + amt ∧
      ∀ p, p ≠ src → p ≠ dst →
        sacBalOf ctx.contractId received.store p = sacBalOf ctx.contractId start.store p) := by
  obtain ⟨spentStore, hSpSt, hSpEq⟩ := SacContractBalance.map_eq_ok hSpend
  obtain ⟨recStore, hRcSt, hRcEq⟩ := SacContractBalance.map_eq_ok hRec
  have hSpStore : spent.store = spentStore := by rw [← hSpEq]
  have hRcStore : received.store = recStore := by rw [← hRcEq]
  rw [hSpStore] at hRcSt
  have hSpEff := sacContract_spend_bal_effect hNonneg hSpSt
  have hRcEff := sacContract_receive_bal_effect hRcSt
  dsimp only [LedgerState.Context.contractId] at hSpEff hRcEff ⊢
  refine ⟨fun hEq => ?_, fun hNe => ?_⟩
  · subst hEq
    intro p
    by_cases hp : p = src
    · subst p; rw [hRcStore, hRcEff.1, hSpEff.1]; omega
    · rw [hRcStore, hRcEff.2 p hp, hSpEff.2 p hp]
  · refine ⟨?_, ?_, fun p hp1 hp2 => ?_⟩
    · rw [hRcStore, hRcEff.2 src hNe, hSpEff.1]
    · rw [hRcStore, hRcEff.1, hSpEff.2 dst (Ne.symm hNe)]
    · rw [hRcStore, hRcEff.2 p hp2, hSpEff.2 p hp1]

private theorem non_temp_preserves_sacBal {ctx : LedgerState.Context} {s₁ s₂ : LedgerState.Store}
    (h : ∀ slot : Storage.Slot Auth.ContractId RuntimeVal,
      slot.durability ≠ .temporary → s₂ slot = s₁ slot)
    (p : Auth.ContractId) :
    sacBalOf ctx.contractId s₂ p = sacBalOf ctx.contractId s₁ p :=
  sacBalOf_eq_of_slot_eq (h ⟨ctx.contractId, .persistent, SacContractBalance.key p⟩ (by simp))

/-- Exact per-party `sacBalOf` effect of `StellarAsset.transfer` between two contract addresses. -/
theorem stellarTransfer_contract_balance_effect {ctx : LedgerState.Context}
    {st next : LedgerState.State} {src dst : Auth.ContractId}
    {mux : Option (BitVec 64)} {amt : Int}
    (hT : StellarAsset.transfer ctx st (.contract src) (.contract dst) mux amt = .ok next) :
    0 ≤ amt ∧
    (src = dst → ∀ p, sacBalOf ctx.contractId next.store p = sacBalOf ctx.contractId st.store p) ∧
    (src ≠ dst →
      sacBalOf ctx.contractId next.store src = sacBalOf ctx.contractId st.store src - amt ∧
      sacBalOf ctx.contractId next.store dst = sacBalOf ctx.contractId st.store dst + amt ∧
      ∀ p, p ≠ src → p ≠ dst →
        sacBalOf ctx.contractId next.store p = sacBalOf ctx.contractId st.store p) := by
  obtain ⟨hNonneg, checked, live, spent, received, _, hAuth, hExt, hSpend, hRec, _, rfl⟩ :=
    StellarAsset.transfer_ok_elim hT
  have hNonNonce := (LedgerState.authorizeAddressOpt_default_preserves hAuth).2
  have hLiveBal : ∀ p, sacBalOf ctx.contractId live.store p = sacBalOf ctx.contractId st.store p :=
    non_temp_preserves_sacBal fun slot hNT => by
      rw [(StellarAsset.extend_preserves_fields hExt).1]
      exact hNonNonce slot fun key hEq => hNT (hEq ▸ LedgerState.nonceSlot_durability key)
  have hMoved := moveBalances_sacBal_effect hNonneg hSpend hRec
  refine ⟨hNonneg, fun hEq p => ?_, fun hNe => ?_⟩
  · simpa [hLiveBal p] using hMoved.1 hEq p
  · obtain ⟨h1, h2, h3⟩ := hMoved.2 hNe
    exact ⟨by simpa [hLiveBal src] using h1, by simpa [hLiveBal dst] using h2,
      fun p hp1 hp2 => by simpa [hLiveBal p] using h3 p hp1 hp2⟩

/-- Exact multi-party balance sum conservation for `StellarAsset.transfer` over any
duplicate-free party list containing both `src` and `dst`. -/
theorem stellarTransfer_conserves_sum {ctx : LedgerState.Context}
    {st next : LedgerState.State} {src dst : Auth.ContractId}
    {mux : Option (BitVec 64)} {amt : Int} {parties : List Auth.ContractId}
    (hNodup : parties.Nodup) (hSrc : src ∈ parties) (hDst : dst ∈ parties)
    (hT : StellarAsset.transfer ctx st (.contract src) (.contract dst) mux amt = .ok next) :
    sumBalances ctx.contractId next.store parties = sumBalances ctx.contractId st.store parties := by
  obtain ⟨_, hSame, hDiff⟩ := stellarTransfer_contract_balance_effect hT
  exact sumBalances_conserves_two hNodup hSrc hDst hSame hDiff

/-- Exact per-party `sacBalOf` effect of `StellarAsset.transferFrom` between two contract addresses. -/
theorem stellarTransferFrom_contract_balance_effect {ctx : LedgerState.Context}
    {st next : LedgerState.State} {spender : StellarAsset.Address}
    {owner dst : Auth.ContractId} {amt : Int}
    (hT : StellarAsset.transferFrom ctx st spender (.contract owner) (.contract dst) amt = .ok next) :
    0 ≤ amt ∧
    (owner = dst → ∀ p, sacBalOf ctx.contractId next.store p = sacBalOf ctx.contractId st.store p) ∧
    (owner ≠ dst →
      sacBalOf ctx.contractId next.store owner = sacBalOf ctx.contractId st.store owner - amt ∧
      sacBalOf ctx.contractId next.store dst = sacBalOf ctx.contractId st.store dst + amt ∧
      ∀ p, p ≠ owner → p ≠ dst →
        sacBalOf ctx.contractId next.store p = sacBalOf ctx.contractId st.store p) := by
  obtain ⟨hNonneg, checked, live, allowStore, spent, received, _,
    hAuth, hExt, hAllow, hSpend, hRec, _, rfl⟩ := StellarAsset.transferFrom_ok_elim hT
  have hNonNonce := (LedgerState.authorizeAddressOpt_default_preserves hAuth).2
  have hDelBal : ∀ p, sacBalOf ctx.contractId allowStore p = sacBalOf ctx.contractId st.store p :=
    non_temp_preserves_sacBal fun slot hNT => by
      rw [SacAllowance.spend_preserves_non_temp hAllow slot hNT,
        (StellarAsset.extend_preserves_fields hExt).1]
      exact hNonNonce slot fun key hEq => hNT (hEq ▸ LedgerState.nonceSlot_durability key)
  have hMoved := moveBalances_sacBal_effect hNonneg hSpend hRec
  refine ⟨hNonneg, fun hEq p => ?_, fun hNe => ?_⟩
  · simpa [hDelBal p] using hMoved.1 hEq p
  · obtain ⟨h1, h2, h3⟩ := hMoved.2 hNe
    exact ⟨by simpa [hDelBal owner] using h1, by simpa [hDelBal dst] using h2,
      fun p hp1 hp2 => by simpa [hDelBal p] using h3 p hp1 hp2⟩

/-- Exact multi-party balance sum conservation for `StellarAsset.transferFrom` over any
duplicate-free party list containing both `owner` and `dst`. -/
theorem stellarTransferFrom_conserves_sum {ctx : LedgerState.Context}
    {st next : LedgerState.State} {spender : StellarAsset.Address}
    {owner dst : Auth.ContractId} {amt : Int} {parties : List Auth.ContractId}
    (hNodup : parties.Nodup) (hOwner : owner ∈ parties) (hDst : dst ∈ parties)
    (hT : StellarAsset.transferFrom ctx st spender (.contract owner) (.contract dst) amt = .ok next) :
    sumBalances ctx.contractId next.store parties = sumBalances ctx.contractId st.store parties := by
  obtain ⟨_, hSame, hDiff⟩ := stellarTransferFrom_contract_balance_effect hT
  exact sumBalances_conserves_two hNodup hOwner hDst hSame hDiff

/-- `StellarAsset.transferFrom` between contract addresses preserves every non-temporary
storage slot outside `SacContractBalance.key` (allowance deduction touches only `.temporary`). -/
theorem stellarTransferFrom_preserves_persistent_other_slots {ctx : LedgerState.Context}
    {st next : LedgerState.State} {spender : StellarAsset.Address}
    {ownerId destId : Auth.ContractId} {amt : Int}
    (hT : StellarAsset.transferFrom ctx st spender (.contract ownerId) (.contract destId) amt = .ok next)
    (slot : Storage.Slot Auth.ContractId RuntimeVal)
    (hNonTemp : slot.durability ≠ .temporary)
    (hOutside : ∀ addr, slot ≠ ctx.storage.slot .persistent (SacContractBalance.key addr)) :
    next.store slot = st.store slot := by
  obtain ⟨_, checked, live, allowStore, spent, received, _,
    hAuth, hExt, hAllow, hSpend, hRec, _, rfl⟩ := StellarAsset.transferFrom_ok_elim hT
  obtain ⟨_, hRc, hRcEq⟩ := SacContractBalance.map_eq_ok hRec
  obtain ⟨_, hSp, hSpEq⟩ := SacContractBalance.map_eq_ok hSpend
  have hRecSlot : received.store slot = spent.store slot := by
    rw [← hRcEq]
    exact SacContractBalance.receive_preserves_other_slot _ _ _ _ _ _ _ _ hRc slot (hOutside destId)
  have hSpSlot : spent.store slot = allowStore slot := by
    rw [← hSpEq]
    exact SacContractBalance.spend_preserves_other_slot _ _ _ _ _ _ _ hSp slot (hOutside ownerId)
  have hAllowSlot := SacAllowance.spend_preserves_non_temp hAllow slot hNonTemp
  have hExtSlot := congrFun (StellarAsset.extend_preserves_fields hExt).1 slot
  have hAuthSlot := (LedgerState.authorizeAddressOpt_default_preserves hAuth).2 slot fun key hEq =>
    hNonTemp (hEq ▸ LedgerState.nonceSlot_durability key)
  change received.store slot = st.store slot
  rw [hRecSlot, hSpSlot, hAllowSlot, hExtSlot, hAuthSlot]

/-! ## 3. `HostBridge` Conservation, Self-Transfer & Companion Lemmas -/

/-- Core SAC contract-to-contract balance conservation for `HostBridge.sacTransfer`:
for any two contract addresses (distinct or equal, existing or absent balance slots),
a successful `sacTransfer` preserves the sum of balances, moves exact `amt` when
distinct, and leaves the balance unchanged on self-transfer. -/
theorem sacTransfer_contract_conserves_sum {env next : EnvState}
    {fromId toId : Auth.ContractId} {amt : Int}
    {fromOpt toOpt : Option SacContractBalance.BalanceValue}
    (hT : HostBridge.sacTransfer env (.contract fromId) (.contract toId) amt = ok next)
    (hFrom : SacContractBalance.read env.ctx.storage env.state.store fromId = .ok fromOpt)
    (hTo : SacContractBalance.read env.ctx.storage env.state.store toId = .ok toOpt) :
    0 ≤ amt ∧
    ∃ fromOpt' toOpt',
      SacContractBalance.read next.ctx.storage next.state.store fromId = .ok fromOpt' ∧
      SacContractBalance.read next.ctx.storage next.state.store toId = .ok toOpt' ∧
      (fromId ≠ toId →
        sacBalanceVal fromOpt' = sacBalanceVal fromOpt - amt ∧
        sacBalanceVal toOpt' = sacBalanceVal toOpt + amt) ∧
      (fromId = toId →
        sacBalanceVal fromOpt' = sacBalanceVal fromOpt ∧
        sacBalanceVal toOpt' = sacBalanceVal toOpt) ∧
      sacBalanceVal fromOpt' + sacBalanceVal toOpt' =
        sacBalanceVal fromOpt + sacBalanceVal toOpt := by
  obtain ⟨st, hTr, rfl⟩ := HostBridge.sacTransfer_elim hT
  obtain ⟨hNonneg, checked, live, spent, received, _, hAuth, hExt, hSpend, hRec, _, rfl⟩ :=
    StellarAsset.transfer_ok_elim hTr
  have hNonNonce := (LedgerState.authorizeAddressOpt_default_preserves hAuth).2
  have hLiveSlot : ∀ owner,
      live.store (env.ctx.storage.slot .persistent (SacContractBalance.key owner)) =
        env.state.store (env.ctx.storage.slot .persistent (SacContractBalance.key owner)) := by
    intro owner
    rw [(StellarAsset.extend_preserves_fields hExt).1]
    exact hNonNonce _ fun key hEq => by
      have hDur := congrArg Storage.Slot.durability hEq
      simp [Storage.Context.slot, LedgerState.nonceSlot_durability] at hDur
  have hFromLive : SacContractBalance.read env.ctx.storage live.store fromId = .ok fromOpt := by
    rw [SacContractBalance.read_congr_slot (hLiveSlot fromId)]; exact hFrom
  have hToLive : SacContractBalance.read env.ctx.storage live.store toId = .ok toOpt := by
    rw [SacContractBalance.read_congr_slot (hLiveSlot toId)]; exact hTo
  obtain ⟨fromOpt', toOpt', hF', hT', hDiff, hSame, hSum⟩ :=
    moveBalances_contract_conserves_sum hNonneg hSpend hRec hFromLive hToLive
  exact ⟨hNonneg, fromOpt', toOpt', hF', hT', hDiff, hSame, hSum⟩

/-- Debit bound companion to `sacTransfer_contract_conserves_sum`: on any successful
contract-to-contract `HostBridge.sacTransfer`, `amt ≤ sacBalanceVal fromOpt`. -/
theorem sacTransfer_contract_amt_le {env next : EnvState}
    {fromId toId : Auth.ContractId} {amt : Int}
    {fromOpt : Option SacContractBalance.BalanceValue}
    (hT : HostBridge.sacTransfer env (.contract fromId) (.contract toId) amt = ok next)
    (hFrom : SacContractBalance.read env.ctx.storage env.state.store fromId = .ok fromOpt) :
    amt ≤ sacBalanceVal fromOpt := by
  obtain ⟨st, hTr, rfl⟩ := HostBridge.sacTransfer_elim hT
  obtain ⟨hNonneg, _, live, spent, _, _, hAuth, hExt, hSpend, _, _, _⟩ :=
    StellarAsset.transfer_ok_elim hTr
  obtain ⟨spentStore, hSpendSt, _⟩ := SacContractBalance.map_eq_ok hSpend
  obtain ⟨prevOpt, _, hR1, _, hLe, _, _⟩ := SacContractBalance.spend_bal_effect hNonneg hSpendSt
  have hNonNonce := (LedgerState.authorizeAddressOpt_default_preserves hAuth).2
  have hLiveSlot :
      live.store (env.ctx.storage.slot .persistent (SacContractBalance.key fromId)) =
        env.state.store (env.ctx.storage.slot .persistent (SacContractBalance.key fromId)) := by
    rw [(StellarAsset.extend_preserves_fields hExt).1]
    exact hNonNonce _ fun key hEq => by
      have hDur := congrArg Storage.Slot.durability hEq
      simp [Storage.Context.slot, LedgerState.nonceSlot_durability] at hDur
  have hFromLive : SacContractBalance.read env.ctx.storage live.store fromId = .ok fromOpt := by
    rw [SacContractBalance.read_congr_slot hLiveSlot]; exact hFrom
  cases hFromLive.symm.trans hR1
  rw [sacBalanceVal_eq_elim]; exact hLe

/-- Multi-party `sumBalances` conservation for `HostBridge.sacTransfer`. -/
theorem sacTransfer_conserves_sum {env next : EnvState}
    {src dst : Auth.ContractId} {amt : Int} {parties : List Auth.ContractId}
    (hNodup : parties.Nodup) (hSrc : src ∈ parties) (hDst : dst ∈ parties)
    (hT : HostBridge.sacTransfer env (.contract src) (.contract dst) amt = ok next) :
    sumBalances env.ctx.contractId next.state.store parties =
      sumBalances env.ctx.contractId env.state.store parties := by
  obtain ⟨st, hTr, rfl⟩ := HostBridge.sacTransfer_elim hT
  exact stellarTransfer_conserves_sum hNodup hSrc hDst hTr

/-- Self-transfer balance conservation for `HostBridge.sacTransfer` over any
`StellarAsset.Address` (classic account or contract). -/
theorem sacTransfer_self_preserves_balance {env next : EnvState}
    {who : StellarAsset.Address} {amt before : Int}
    (hT : HostBridge.sacTransfer env who who amt = ok next)
    (hBefore : StellarAsset.rawBalance env.ctx env.state who = .ok (before, env.state)) :
    0 ≤ amt ∧ 0 ≤ before ∧
    ∃ afterState, StellarAsset.rawBalance next.ctx next.state who = .ok (before, afterState) := by
  obtain ⟨st, hTr, rfl⟩ := HostBridge.sacTransfer_elim hT
  exact StellarAsset.transfer_self_preserves_balance hTr hBefore

/-- Core SAC contract-to-contract balance conservation for `HostBridge.tokenTransferFrom`. -/
theorem tokenTransferFrom_contract_conserves_sum {env next : EnvState}
    {spender : StellarAsset.Address} {ownerId destId : Auth.ContractId} {amt : Int}
    {ownerOpt destOpt : Option SacContractBalance.BalanceValue}
    (hT : HostBridge.tokenTransferFrom env spender (.contract ownerId) (.contract destId) amt = ok next)
    (hOwner : SacContractBalance.read env.ctx.storage env.state.store ownerId = .ok ownerOpt)
    (hDest : SacContractBalance.read env.ctx.storage env.state.store destId = .ok destOpt) :
    0 ≤ amt ∧
    ∃ ownerOpt' destOpt',
      SacContractBalance.read next.ctx.storage next.state.store ownerId = .ok ownerOpt' ∧
      SacContractBalance.read next.ctx.storage next.state.store destId = .ok destOpt' ∧
      (ownerId ≠ destId →
        sacBalanceVal ownerOpt' = sacBalanceVal ownerOpt - amt ∧
        sacBalanceVal destOpt' = sacBalanceVal destOpt + amt) ∧
      (ownerId = destId →
        sacBalanceVal ownerOpt' = sacBalanceVal ownerOpt ∧
        sacBalanceVal destOpt' = sacBalanceVal destOpt) ∧
      sacBalanceVal ownerOpt' + sacBalanceVal destOpt' =
        sacBalanceVal ownerOpt + sacBalanceVal destOpt := by
  obtain ⟨st, hTr, rfl⟩ := HostBridge.tokenTransferFrom_elim hT
  obtain ⟨hNonneg, checked, live, allowStore, spent, received, _,
    hAuth, hExt, hAllow, hSpend, hRec, _, rfl⟩ := StellarAsset.transferFrom_ok_elim hTr
  have hNonNonce := (LedgerState.authorizeAddressOpt_default_preserves hAuth).2
  have hDelSlot : ∀ addr,
      allowStore (env.ctx.storage.slot .persistent (SacContractBalance.key addr)) =
        env.state.store (env.ctx.storage.slot .persistent (SacContractBalance.key addr)) := by
    intro addr
    rw [SacAllowance.spend_preserves_non_temp hAllow _ (by simp [Storage.Context.slot]),
      (StellarAsset.extend_preserves_fields hExt).1]
    exact hNonNonce _ fun key hEq => by
      have hDur := congrArg Storage.Slot.durability hEq
      simp [Storage.Context.slot, LedgerState.nonceSlot_durability] at hDur
  have hOwnerDel : SacContractBalance.read env.ctx.storage allowStore ownerId = .ok ownerOpt := by
    rw [SacContractBalance.read_congr_slot (hDelSlot ownerId)]; exact hOwner
  have hDestDel : SacContractBalance.read env.ctx.storage allowStore destId = .ok destOpt := by
    rw [SacContractBalance.read_congr_slot (hDelSlot destId)]; exact hDest
  obtain ⟨ownerOpt', destOpt', hO', hD', hDiff, hSame, hSum⟩ :=
    moveBalances_contract_conserves_sum hNonneg hSpend hRec hOwnerDel hDestDel
  exact ⟨hNonneg, ownerOpt', destOpt', hO', hD', hDiff, hSame, hSum⟩

/-- `HostBridge.tokenTransferFrom` between contract addresses preserves every non-temporary
storage slot outside `SacContractBalance.key`. -/
theorem tokenTransferFrom_contract_preserves_persistent_other_slots {env next : EnvState}
    {spender : StellarAsset.Address} {ownerId destId : Auth.ContractId} {amt : Int}
    (hT : HostBridge.tokenTransferFrom env spender (.contract ownerId) (.contract destId) amt = ok next)
    (slot : Storage.Slot Auth.ContractId RuntimeVal)
    (hNonTemp : slot.durability ≠ .temporary)
    (hOutside : ∀ addr, slot ≠ env.ctx.storage.slot .persistent (SacContractBalance.key addr)) :
    next.state.store slot = env.state.store slot := by
  obtain ⟨st, hTr, rfl⟩ := HostBridge.tokenTransferFrom_elim hT
  exact stellarTransferFrom_preserves_persistent_other_slots hTr slot hNonTemp hOutside

/-- `HostBridge.tokenBalance` on a contract address returns `sacBalanceVal opt` and preserves
every `SacContractBalance.read` entry. -/
theorem tokenBalance_reads_contract_val {env next : EnvState}
    {id : Auth.ContractId} {bal : Int} {opt : Option SacContractBalance.BalanceValue}
    (hBal : HostBridge.tokenBalance env (.contract id) = ok (bal, next))
    (hRead : SacContractBalance.read env.ctx.storage env.state.store id = .ok opt) :
    bal = sacBalanceVal opt ∧
    ∀ owner opt',
      SacContractBalance.read env.ctx.storage env.state.store owner = .ok opt' →
      SacContractBalance.read next.ctx.storage next.state.store owner = .ok opt' := by
  obtain ⟨pSt, hb, rfl⟩ := HostBridge.liftHost_val_env_ok hBal
  obtain ⟨live, hExt, hRaw, _⟩ := StellarAsset.balance_extends_ttl hb
  have hLiveStore := (StellarAsset.extend_preserves_fields hExt).1
  obtain ⟨⟨val, st1⟩, hCb, hEq⟩ := SacContractBalance.map_eq_ok hRaw
  obtain ⟨hValEq, hStEq'⟩ := Prod.mk.inj hEq
  subst hValEq
  have hStEq : pSt.store = st1 := by rw [← hStEq']
  have hValPres : ∀ owner,
      Storage.valueAt st1 (env.ctx.storage.slot .persistent (SacContractBalance.key owner)) =
        Storage.valueAt env.state.store (env.ctx.storage.slot .persistent (SacContractBalance.key owner)) := by
    unfold SacContractBalance.balance at hCb
    obtain ⟨rawOpt, _, hCb⟩ := SacContractBalance.successfulBind hCb
    cases rawOpt with
    | none =>
      simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hCb
      obtain ⟨_, hSt1⟩ := hCb
      subst hSt1
      intro owner; rw [hLiveStore]
    | some raw =>
      obtain ⟨extStore, hExtBal, hCb⟩ := SacContractBalance.successfulBind hCb
      obtain ⟨v, _, hDone⟩ := SacContractBalance.successfulBind hCb
      simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hDone
      obtain ⟨_, hSt1⟩ := hDone
      subst hSt1
      intro owner
      by_cases hOwn : owner = id
      · subst hOwn
        rw [(SacContractBalance.extend_effect env.ctx.storage env.ctx.time live.store extStore
          owner hExtBal).1, hLiveStore]
      · have hEqOther := Storage.extend_contract_data_ttl_other_slot
          _ _ _ _ _ _ _ _ (SacContractBalance.mapError_eq_ok hExtBal) _ (sacSlot_ne_of_ne hOwn env.ctx.storage)
        simp only [Storage.valueAt, hEqOther, hLiveStore]
  have hBalEq : val = sacBalanceVal opt := by
    unfold SacContractBalance.balance at hCb
    obtain ⟨rawOpt, hRawRead, hCb⟩ := SacContractBalance.successfulBind hCb
    rw [hLiveStore] at hRawRead
    unfold SacContractBalance.read at hRead
    rw [hRawRead] at hRead
    simp only [Bind.bind, Except.bind] at hRead
    cases rawOpt with
    | none =>
      simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hCb
      obtain ⟨hV0, _⟩ := hCb
      simp only [Option.mapM, Pure.pure, Except.pure, Except.ok.injEq] at hRead
      subst hRead; exact hV0.symm
    | some raw =>
      obtain ⟨_, _, hCb⟩ := SacContractBalance.successfulBind hCb
      obtain ⟨v, hDec, hDone⟩ := SacContractBalance.successfulBind hCb
      simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hDone
      obtain ⟨hVv, _⟩ := hDone
      simp only [Option.mapM, Functor.map, Except.map, hDec, Except.ok.injEq] at hRead
      subst hRead; exact hVv.symm
  refine ⟨hBalEq, fun owner opt' hReadOwn => ?_⟩
  simp only [SacContractBalance.read, SacContractBalance.readRaw,
    SacContractBalance.readLedgerSlot, hStEq, hValPres owner]
  exact hReadOwn

/-- `HostBridge.tokenBalance` preserves `activeFrames`. -/
theorem tokenBalance_preserves_activeFrames {env next : EnvState}
    {account : StellarAsset.Address} {bal : Int}
    (hBal : HostBridge.tokenBalance env account = ok (bal, next)) :
    next.state.activeFrames = env.state.activeFrames := by
  obtain ⟨pSt, hb, rfl⟩ := HostBridge.liftHost_val_env_ok hBal
  obtain ⟨live, hExt, hRaw, _⟩ := StellarAsset.balance_extends_ttl hb
  have hExtFr : live.auth = env.state.auth ∧
      live.signedAuthorization = env.state.signedAuthorization :=
    ⟨by unfold StellarAsset.extend at hExt; obtain ⟨_, _, hDone⟩ := SacContractBalance.successfulBind hExt; cases hDone; rfl,
     (StellarAsset.extend_preserves_fields hExt).2.1⟩
  have hRawFr : pSt.auth = live.auth ∧
      pSt.signedAuthorization = live.signedAuthorization := by
    have hF := StellarAsset.rawBalance_preserves_fields hRaw
    cases account with
    | account _ =>
      unfold StellarAsset.rawBalance at hRaw
      obtain ⟨_, _, hRaw⟩ := SacContractBalance.successfulBind hRaw
      obtain ⟨_, _, hEq⟩ := SacContractBalance.map_eq_ok hRaw
      have h2 := (Prod.mk.inj hEq).2
      rw [← h2]; exact ⟨rfl, rfl⟩
    | contract _ =>
      unfold StellarAsset.rawBalance at hRaw
      obtain ⟨⟨_, _⟩, _, hEq⟩ := SacContractBalance.map_eq_ok hRaw
      have h2 := (Prod.mk.inj hEq).2
      rw [← h2]; exact ⟨rfl, rfl⟩
  change pSt.activeFrames = env.state.activeFrames
  simp only [LedgerState.State.activeFrames, hRawFr.1, hRawFr.2, hExtFr.1, hExtFr.2]

/-- `HostBridge.sacTransfer` between contracts preserves `signedAuthorization = none`,
`auth.frames`, and `auth.source`. -/
theorem sacTransfer_contract_preserves_source_auth {env next : EnvState}
    {fromId toId : Auth.ContractId} {amt : Int}
    (noSigned : env.state.signedAuthorization = none)
    (h : HostBridge.sacTransfer env (.contract fromId) (.contract toId) amt = ok next) :
    next.state.signedAuthorization = none ∧
    next.state.auth.frames = env.state.auth.frames ∧
    next.state.auth.source = env.state.auth.source := by
  obtain ⟨st, hTr, rfl⟩ := HostBridge.sacTransfer_elim h
  obtain ⟨_, checked, live, spent, received, _, hAuth, hExt, hSpend, hRec, _, rfl⟩ :=
    StellarAsset.transfer_ok_elim hTr
  have hAuthFields : checked.signedAuthorization = none ∧
      checked.auth.frames = env.state.auth.frames ∧
      checked.auth.source = env.state.auth.source := by
    unfold StellarAsset.authorize LedgerState.authorizeAddressOpt at hAuth
    simp only [noSigned, StellarAsset.Address.toStrKey, Except.mapError, Except.map] at hAuth
    cases hA : SourceAccountAuth.authorizeContract env.state.auth fromId .current with
    | error => simp [hA] at hAuth
    | ok auth' =>
      simp only [hA, Except.ok.injEq] at hAuth
      subst checked
      unfold SourceAccountAuth.authorizeContract at hA
      cases hFr : env.state.auth.frames with
      | nil => simp [hFr] at hA
      | cons f fs =>
        simp only [hFr] at hA
        cases hTry : InvokerAuth.tryAuthorize (f :: fs) env.state.auth.invokerTrackers
            fromId .current with
        | none => simp [hTry] at hA
        | some tr =>
          simp only [hTry, Except.ok.injEq] at hA
          subst auth'
          exact ⟨rfl, rfl, rfl⟩
  have hExtFields : live.signedAuthorization = checked.signedAuthorization ∧
      live.auth = checked.auth := by
    unfold StellarAsset.extend at hExt
    obtain ⟨_, _, hDone⟩ := SacContractBalance.successfulBind hExt
    cases hDone; exact ⟨rfl, rfl⟩
  obtain ⟨_, _, hSpEq⟩ := SacContractBalance.map_eq_ok hSpend
  obtain ⟨_, _, hRcEq⟩ := SacContractBalance.map_eq_ok hRec
  have hSpendFields : spent.signedAuthorization = live.signedAuthorization ∧
      spent.auth = live.auth := by cases hSpEq; exact ⟨rfl, rfl⟩
  have hRecFields : received.signedAuthorization = spent.signedAuthorization ∧
      received.auth = spent.auth := by cases hRcEq; exact ⟨rfl, rfl⟩
  exact ⟨by rw [hRecFields.1, hSpendFields.1, hExtFields.1, hAuthFields.1],
    by rw [hRecFields.2, hSpendFields.2, hExtFields.2, hAuthFields.2.1],
    by rw [hRecFields.2, hSpendFields.2, hExtFields.2, hAuthFields.2.2]⟩

/-- `HostBridge.requireAuth` preserves all SAC contract balances (nonces are `.temporary`,
balances `.persistent`). -/
theorem requireAuth_preserves_sacBal {env next : EnvState} {who : StellarAsset.Address}
    (h : HostBridge.requireAuth env who = ok next) (tokenId owner : Auth.ContractId) :
    sacBalOf tokenId next.state.store owner = sacBalOf tokenId env.state.store owner := by
  apply sacBalOf_eq_of_slot_eq
  exact HostBridge.requireAuth_preserves_non_temp_slots h
    ⟨tokenId, .persistent, SacContractBalance.key owner⟩ (by simp)

/-! ## Read existence, exact two-balance effect, and auth-state frames -/

/-- `tokenBalance` on a contract reads that contract's balance entry: the entry decodes, the
returned amount is its value (`0` when absent), and every balance entry readable before is
readable, unchanged, afterwards. -/
theorem tokenBalance_reads_contract_fresh {env next : EnvState}
    {id : Auth.ContractId} {bal : Int}
    (hBal : tokenBalance env (.contract id) = ok (bal, next)) :
    ∃ opt,
      SacContractBalance.read env.ctx.storage env.state.store id = .ok opt ∧
      bal = sacBalanceVal opt ∧
      ∀ owner opt',
        SacContractBalance.read env.ctx.storage env.state.store owner = .ok opt' →
        SacContractBalance.read next.ctx.storage next.state.store owner = .ok opt' := by
  have hRead : ∃ opt, SacContractBalance.read env.ctx.storage env.state.store id = .ok opt := by
    obtain ⟨_, hb, _⟩ := liftHost_val_env_ok hBal
    obtain ⟨_, hExt, hRaw, _⟩ := StellarAsset.balance_extends_ttl hb
    obtain ⟨⟨_, _⟩, hCb, _⟩ := SacContractBalance.map_eq_ok hRaw
    unfold SacContractBalance.balance at hCb
    obtain ⟨rawOpt, hRawRead, hCb⟩ := SacContractBalance.successfulBind hCb
    rw [(StellarAsset.extend_preserves_fields hExt).1] at hRawRead
    cases rawOpt with
    | none =>
      refine ⟨none, ?_⟩; unfold SacContractBalance.read; rw [hRawRead]
      simp [Option.mapM, Pure.pure, Except.pure, Bind.bind, Except.bind]
    | some raw =>
      obtain ⟨_, _, hCb⟩ := SacContractBalance.successfulBind hCb
      obtain ⟨v, hDec, _⟩ := SacContractBalance.successfulBind hCb
      refine ⟨some v, ?_⟩; unfold SacContractBalance.read; rw [hRawRead]
      simp [Option.mapM, Functor.map, Except.map, hDec, Bind.bind, Except.bind]
  obtain ⟨opt, hOpt⟩ := hRead
  exact ⟨opt, hOpt, tokenBalance_reads_contract_val hBal hOpt⟩

/-- `tokenBalance` does not touch signed authorization entries. -/
theorem tokenBalance_preserves_signedAuthorization {env next : EnvState}
    {account : StellarAsset.Address} {bal : Int}
    (hBal : tokenBalance env account = ok (bal, next)) :
    next.state.signedAuthorization = env.state.signedAuthorization := by
  obtain ⟨_, hb, rfl⟩ := liftHost_val_env_ok hBal
  obtain ⟨_, hExt, hRaw, _⟩ := StellarAsset.balance_extends_ttl hb
  exact ((StellarAsset.rawBalance_preserves_fields hRaw).2.1).trans
    (StellarAsset.extend_preserves_fields hExt).2.1

private theorem sacSlot_non_nonce (ctx : LedgerState.StorageContext) (owner : Auth.ContractId)
    (key : AuthNonce.Key) :
    ctx.slot .persistent (SacContractBalance.key owner) ≠ LedgerState.nonceSlot key := fun hEq => by
  have hDur := congrArg Storage.Slot.durability hEq
  simp [Storage.Context.slot, LedgerState.nonceSlot_durability] at hDur

/-- A successful `tokenTransferFrom` out of a contract read the owner's balance entry. -/
theorem tokenTransferFrom_contract_owner_read_exists {env next : EnvState}
    {spender : StellarAsset.Address} {ownerId destId : Auth.ContractId} {amt : Int}
    (hT : tokenTransferFrom env spender (.contract ownerId) (.contract destId) amt = ok next) :
    ∃ ownerOpt, SacContractBalance.read env.ctx.storage env.state.store ownerId = .ok ownerOpt := by
  obtain ⟨_, hTr, rfl⟩ := tokenTransferFrom_elim hT
  obtain ⟨hNonneg, _, _, allowStore, _, _, _, hAuth, hExt, hAllow, hSpend, _, _, _⟩ :=
    StellarAsset.transferFrom_ok_elim hTr
  obtain ⟨_, hSpendSt, _⟩ := SacContractBalance.map_eq_ok hSpend
  obtain ⟨prevOpt, _, hR1, _, _, _, _⟩ := SacContractBalance.spend_bal_effect hNonneg hSpendSt
  let s := env.ctx.storage.slot .persistent (SacContractBalance.key ownerId)
  have hNT : s.durability ≠ .temporary := by simp [s, Storage.Context.slot]
  have hSlot : allowStore s = env.state.store s := by
    rw [SacAllowance.spend_preserves_non_temp hAllow s hNT,
      congrFun (StellarAsset.extend_preserves_fields hExt).1 s,
      (LedgerState.authorizeAddressOpt_default_preserves hAuth).2 s
        fun key hEq => hNT (hEq ▸ LedgerState.nonceSlot_durability key)]
  exact ⟨prevOpt, (SacContractBalance.read_congr_slot hSlot).symm ▸ hR1⟩

/-- A successful `sacTransfer` out of a contract read the sender's balance entry. -/
theorem sacTransfer_contract_sender_read_exists {env next : EnvState}
    {fromId : Auth.ContractId} {dest : StellarAsset.Address} {amt : Int}
    (hT : sacTransfer env (.contract fromId) dest amt = ok next) :
    ∃ fromOpt, SacContractBalance.read env.ctx.storage env.state.store fromId = .ok fromOpt := by
  obtain ⟨st, hTr, rfl⟩ := sacTransfer_elim hT
  obtain ⟨hNonneg, _, live, spent, _, _, hAuth, hExt, hSpend, _, _, _⟩ :=
    StellarAsset.transfer_ok_elim hTr
  obtain ⟨spentStore, hSpendSt, _⟩ := SacContractBalance.map_eq_ok hSpend
  obtain ⟨prevOpt, _, hR1, _, _, _, _⟩ := SacContractBalance.spend_bal_effect hNonneg hSpendSt
  have hLiveSlot :
      live.store (env.ctx.storage.slot .persistent (SacContractBalance.key fromId)) =
        env.state.store (env.ctx.storage.slot .persistent (SacContractBalance.key fromId)) := by
    rw [(StellarAsset.extend_preserves_fields hExt).1]
    exact (LedgerState.authorizeAddressOpt_default_preserves hAuth).2 _ (sacSlot_non_nonce _ _)
  exact ⟨prevOpt, (SacContractBalance.read_congr_slot hLiveSlot).symm ▸ hR1⟩

/-- A successful contract-to-contract `sacTransfer` read the destination's balance entry. -/
theorem sacTransfer_contract_dest_read_exists {env next : EnvState}
    {fromId destId : Auth.ContractId} {amt : Int}
    (hT : sacTransfer env (.contract fromId) (.contract destId) amt = ok next) :
    ∃ destOpt, SacContractBalance.read env.ctx.storage env.state.store destId = .ok destOpt := by
  obtain ⟨st, hTr, rfl⟩ := sacTransfer_elim hT
  obtain ⟨hNonneg, _, live, spent, received, _, hAuth, hExt, hSpend, hRec, _, _⟩ :=
    StellarAsset.transfer_ok_elim hTr
  obtain ⟨spentStore, hSpendSt, hSpEq⟩ := SacContractBalance.map_eq_ok hSpend
  obtain ⟨_, _, _, _, _, _, hSpOther⟩ := SacContractBalance.spend_bal_effect hNonneg hSpendSt
  obtain ⟨recStore, hRecSt, _⟩ := SacContractBalance.map_eq_ok hRec
  obtain ⟨midOpt, _, hR1, _, _, _, _⟩ := SacContractBalance.receive_bal_effect hRecSt
  have hLiveSlot :
      live.store (env.ctx.storage.slot .persistent (SacContractBalance.key destId)) =
        env.state.store (env.ctx.storage.slot .persistent (SacContractBalance.key destId)) := by
    rw [(StellarAsset.extend_preserves_fields hExt).1]
    exact (LedgerState.authorizeAddressOpt_default_preserves hAuth).2 _ (sacSlot_non_nonce _ _)
  by_cases hSame : destId = fromId
  · subst hSame
    obtain ⟨prevOpt, _, hRS1, _, _, _, _⟩ := SacContractBalance.spend_bal_effect hNonneg hSpendSt
    exact ⟨prevOpt, (SacContractBalance.read_congr_slot hLiveSlot).symm ▸ hRS1⟩
  · have hSpSlot :
        spent.store (env.ctx.storage.slot .persistent (SacContractBalance.key destId)) =
          live.store (env.ctx.storage.slot .persistent (SacContractBalance.key destId)) := by
      rw [← hSpEq]
      exact hSpOther _ (sacSlot_ne_of_ne hSame env.ctx.storage)
    exact ⟨midOpt, (SacContractBalance.read_congr_slot (hSpSlot.trans hLiveSlot)).symm ▸ hR1⟩

/-- Exact effect of a contract-to-contract `sacTransfer` when both balance entries exist:
the amount is in range, the sender loses exactly `amt`, the receiver gains exactly `amt`, both
entries still exist, and every other contract's balance slot is unchanged. -/
theorem sacTransfer_contract_exact_effect {env next : EnvState}
    {lId pId : Auth.ContractId} {amt : Int}
    {lBefore pBefore : SacContractBalance.BalanceValue}
    (hNe : lId ≠ pId)
    (hT : sacTransfer env (.contract lId) (.contract pId) amt = ok next)
    (hReadL : SacContractBalance.read env.ctx.storage env.state.store lId = .ok (some lBefore))
    (hReadP : SacContractBalance.read env.ctx.storage env.state.store pId = .ok (some pBefore)) :
    0 ≤ amt ∧ amt ≤ lBefore.amount ∧
    (∃ lAfter pAfter : SacContractBalance.BalanceValue,
      SacContractBalance.read next.ctx.storage next.state.store lId = .ok (some lAfter) ∧
      SacContractBalance.read next.ctx.storage next.state.store pId = .ok (some pAfter) ∧
      lAfter.amount = lBefore.amount - amt ∧ pAfter.amount = pBefore.amount + amt ∧
      lAfter.amount + pAfter.amount = lBefore.amount + pBefore.amount) ∧
    (∀ other : Auth.ContractId, other ≠ lId → other ≠ pId →
      next.state.store (env.ctx.storage.slot .persistent (SacContractBalance.key other)) =
        env.state.store (env.ctx.storage.slot .persistent (SacContractBalance.key other))) := by
  obtain ⟨hAmt0, lOpt', pOpt', hRL', hRP', hDiff, -, hCons⟩ :=
    sacTransfer_contract_conserves_sum hT hReadL hReadP
  have hAmtLe : amt ≤ lBefore.amount := by
    simpa [sacBalanceVal] using sacTransfer_contract_amt_le hT hReadL
  obtain ⟨st, hTr, rfl⟩ := sacTransfer_elim hT
  obtain ⟨_, _, live, spent, received, _, hAuth, hExt, hSpend, hRec, _, rfl⟩ :=
    StellarAsset.transfer_ok_elim hTr
  obtain ⟨spentStore, hSpSt, hSpEq⟩ := SacContractBalance.map_eq_ok hSpend
  obtain ⟨recStore, hRcSt, hRcEq⟩ := SacContractBalance.map_eq_ok hRec
  have hSpStore : spent.store = spentStore := by rw [← hSpEq]
  have hRcStore : received.store = recStore := by rw [← hRcEq]
  rw [hSpStore] at hRcSt
  have hLiveSlot : ∀ owner,
      live.store (env.ctx.storage.slot .persistent (SacContractBalance.key owner)) =
        env.state.store (env.ctx.storage.slot .persistent (SacContractBalance.key owner)) :=
    fun owner => by
      rw [congrFun (StellarAsset.extend_preserves_fields hExt).1]
      exact (LedgerState.authorizeAddressOpt_default_preserves hAuth).2 _ (sacSlot_non_nonce _ _)
  have hLiveL : SacContractBalance.read env.ctx.storage live.store lId = .ok (some lBefore) := by
    rw [SacContractBalance.read_congr_slot (hLiveSlot lId)]; exact hReadL
  obtain ⟨-, -, hFitsL, hValL, hSpOther⟩ :=
    SacContractBalance.spend_existing_effect _ _ _ _ _ _ _ _ hLiveL hSpSt
  obtain ⟨_, pAfter, _, hRecP, _, _, hRcOther⟩ := SacContractBalance.receive_bal_effect hRcSt
  have hRecL : SacContractBalance.read env.ctx.storage recStore lId =
      .ok (some { lBefore with amount := lBefore.amount - amt }) :=
    SacContractBalance.read_of_valueAt_encode hLiveL
      (by simpa [Storage.valueAt, hRcOther _ (sacSlot_ne_of_ne hNe env.ctx.storage)] using hValL)
      hFitsL
  rw [← hRcStore] at hRecL hRecP
  dsimp only at hRL' hRP'
  cases hRL'.symm.trans hRecL; cases hRP'.symm.trans hRecP
  obtain ⟨hLA, hPA⟩ := hDiff hNe
  refine ⟨hAmt0, hAmtLe, ⟨_, _, hRecL, hRecP, hLA, hPA, hCons⟩, fun other hNeL hNeP => ?_⟩
  change received.store _ = env.state.store _
  rw [hRcStore, hRcOther _ (sacSlot_ne_of_ne hNeP _),
    hSpOther _ (sacSlot_ne_of_ne hNeL _), hLiveSlot other]

end SorobanLeanAeneas.SacConservation
