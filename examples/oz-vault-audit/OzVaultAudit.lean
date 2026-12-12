import SorobanLean.OpenZeppelin.FungibleVault

/-! Concise OpenZeppelin-style `Ownable` + `Pausable` + virtual-offset `FungibleVault` audit. -/
namespace OzVaultAudit
open SorobanLean SorobanLean.Host SorobanLean.OpenZeppelin

def ownerCodec : SDK.Storage.Codec Unit RuntimeVal (BitVec 256) RuntimeVal HostError :=
  ⟨fun _ => .symbol "Owner".toUTF8, .address, fun | .address a => .ok a | _ => .error .unexpectedType⟩
def pausedCodec : SDK.Storage.Codec Unit RuntimeVal Bool RuntimeVal HostError :=
  ⟨fun _ => .vector [.symbol "Paused".toUTF8], .bool, fun | .bool b => .ok b | _ => .error .unexpectedType⟩
def sharesCodec : SDK.Storage.Codec (BitVec 256) RuntimeVal Int RuntimeVal HostError :=
  ⟨fun u => .vector [.symbol "Balance".toUTF8, .address u], fun n => .int128 .signed (BitVec.ofInt 128 n),
   fun | .int128 .signed r => .ok r.toInt | _ => .error .unexpectedType⟩
def getOpt (sctx : LedgerState.StorageContext) (st : LedgerState.Store) (d : Storage.Durability)
    (c : SDK.Storage.Codec k RuntimeVal v RuntimeVal HostError) (key : k) : Except HostError (Option v) :=
  (SDK.Storage.get sctx st d c key).mapError fun | .host e => HostError.ofStorageError e | .conversion e => e

def previewDeposit (assets totalAssets totalSupply offset : Nat) : Nat :=
  (assets * (totalSupply + 10 ^ offset)) / (totalAssets + 1)
def previewRedeem (shares totalAssets totalSupply offset : Nat) : Nat :=
  (shares * (totalAssets + 1)) / (totalSupply + 10 ^ offset)

/-- The example uses natural-number amounts. These equalities concern the pure
    conversion formulas, independent of the example's simplified storage layout. -/
theorem previewDeposit_eq_vault (a A S offset : Nat) :
    (previewDeposit a A S offset : Int) = FungibleVault.previewDeposit A S offset a := by
  by_cases h : a = 0 <;>
    simp [previewDeposit, FungibleVault.previewDeposit, h, FungibleVault.mulDivFloorNonneg,
      FungibleVault.effectiveSupply, FungibleVault.effectiveAssets, FungibleVault.virtualShares]

theorem previewRedeem_eq_vault (s A S offset : Nat) :
    (previewRedeem s A S offset : Int) = FungibleVault.previewRedeem A S offset s := by
  by_cases h : s = 0 <;>
    simp [previewRedeem, FungibleVault.previewRedeem, h, FungibleVault.mulDivFloorNonneg,
      FungibleVault.effectiveSupply, FungibleVault.effectiveAssets, FungibleVault.virtualShares]

def pause (st : LedgerState.State) (ctx : LedgerState.Context) : Except HostError (Unit × LedgerState.State) := do
  let some owner ← getOpt ctx.storage st.store .instance ownerCodec () | throw (.hostError 0 2100)
  let authed ← SDK.Address.require_auth st owner (some ctx)
  if (← getOpt ctx.storage authed.store .instance pausedCodec ()).getD false then throw (.hostError 0 1000)
  let store ← (SDK.Storage.set ctx.storage authed.store .instance pausedCodec () true).mapError HostError.ofStorageError
  return ((), { authed with store })

structure DepositReq where
  (user vault : BitVec 256) (assets totalAssets totalSupply offset : Nat) (vaultCtx sacCtx : LedgerState.Context)

def deposit (st : LedgerState.State) (req : DepositReq) : Except HostError (Nat × LedgerState.State) := do
  if (← getOpt req.vaultCtx.storage st.store .instance pausedCodec ()).getD false then throw (.hostError 0 1000)
  let authed ← SDK.Address.require_auth st req.user (some req.vaultCtx)
  let shares := previewDeposit req.assets req.totalAssets req.totalSupply req.offset
  if shares == 0 && decide (0 < req.assets) then throw (.hostError 0 411)
  let paid ← StellarAsset.transfer req.sacCtx authed (.contract req.user) (.contract req.vault) none (Int.ofNat req.assets)
  let prev := (← getOpt req.vaultCtx.storage paid.store .persistent sharesCodec req.user).getD 0
  let store ← (SDK.Storage.set req.vaultCtx.storage paid.store .persistent sharesCodec req.user
    (prev + Int.ofNat shares)).mapError HostError.ofStorageError
  return (shares, { paid with store })

theorem pause_unauthorized_rollback (st : LedgerState.State) (ctx : LedgerState.Context) (owner : BitVec 256)
    (hOwn : getOpt ctx.storage st.store .instance ownerCodec () = .ok (some owner))
    (hNoSig : st.signedAuthorization = none) (hFr : st.auth.frames ≠ []) (hNe : owner ≠ st.auth.source) :
    LedgerState.runAtomic pause st ctx = (.error (.hostError 9 6), st) :=
  LedgerState.runAtomic_error <| by
    simp [pause, hOwn, SDK.Address.require_auth_wrong_source (some ctx) hNoSig hFr hNe, Bind.bind, Except.bind]

theorem deposit_paused_rollback (st : LedgerState.State) (req : DepositReq)
    (hPaused : getOpt req.vaultCtx.storage st.store .instance pausedCodec () = .ok (some true)) :
    LedgerState.runAtomic deposit st req = (.error (.hostError 0 1000), st) :=
  LedgerState.runAtomic_error <| by simp [deposit, hPaused, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

theorem deposit_zero_shares_rollback (st authed : LedgerState.State) (req : DepositReq)
    (hUnpaused : getOpt req.vaultCtx.storage st.store .instance pausedCodec () = .ok none)
    (hAuth : SDK.Address.require_auth st req.user (some req.vaultCtx) = .ok authed)
    (hPos : 0 < req.assets) (hZero : previewDeposit req.assets req.totalAssets req.totalSupply req.offset = 0) :
    LedgerState.runAtomic deposit st req = (.error (.hostError 0 411), st) :=
  LedgerState.runAtomic_error <| by
    simp [deposit, hUnpaused, hAuth, hPos, hZero, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

theorem deposit_redeem_no_free_money (depositedAssets totalAssets totalSupply offset : Nat) :
    let shares := previewDeposit depositedAssets totalAssets totalSupply offset
    previewRedeem shares (totalAssets + depositedAssets) (totalSupply + shares) offset ≤ depositedAssets := by
  intro shares
  apply Int.ofNat_le.mp
  rw [previewRedeem_eq_vault, Int.natCast_add, Int.natCast_add]
  unfold shares
  rw [previewDeposit_eq_vault]
  exact FungibleVault.deposit_then_redeem_no_free_money (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) offset (Int.natCast_nonneg _)

theorem sac_balance_conservation {ctx : LedgerState.Context} {st next : LedgerState.State}
    {user vault : Auth.ContractId} {amt : Int} {u0 v0 : Option SacContractBalance.BalanceValue} (hNe : user ≠ vault)
    (hU : SacContractBalance.read ctx.storage st.store user = .ok u0)
    (hV : SacContractBalance.read ctx.storage st.store vault = .ok v0)
    (hTr : StellarAsset.transfer ctx st (.contract user) (.contract vault) none amt = .ok next) :
    ∃ u1 v1, SacContractBalance.read ctx.storage next.store user = .ok u1 ∧
      SacContractBalance.read ctx.storage next.store vault = .ok (some v1) ∧
      u1.elim 0 (·.amount) + v1.amount = u0.elim 0 (·.amount) + v0.elim 0 (·.amount) := by
  obtain ⟨hNN, _, live, spent, rec, _, hAuth, hExt, hSp, hRc, _, rfl⟩ := StellarAsset.transfer_ok_elim hTr
  obtain ⟨spS, hSpS, hSpEq⟩ := SacContractBalance.map_eq_ok hSp; obtain ⟨rcS, hRcS, hRcEq⟩ := SacContractBalance.map_eq_ok hRc
  have hLive (a) : live.store (ctx.storage.slot .persistent (SacContractBalance.key a)) =
      st.store (ctx.storage.slot .persistent (SacContractBalance.key a)) := by
    rw [(StellarAsset.extend_preserves_fields hExt).1]
    exact (LedgerState.authorizeAddressOpt_default_preserves hAuth).2 _ fun k h => by
      have := congrArg Storage.Slot.durability h; simp [Storage.Context.slot, LedgerState.nonceSlot_durability] at this
  have hNeS {a b} (h : a ≠ b) :
      ctx.storage.slot .persistent (SacContractBalance.key a) ≠ ctx.storage.slot .persistent (SacContractBalance.key b) :=
    fun e => h (SacContractBalance.key_injective (by simpa [Storage.Context.slot] using congrArg Storage.Slot.key e))
  obtain ⟨_, uMid, hRU, hMidU, _, _, hSpO⟩ := SacContractBalance.spend_bal_effect hNN hSpS
  rw [← show spent.store = spS by rw [← hSpEq]] at hMidU hSpO
  obtain ⟨_, vPost, hRV, hPostV, _, _, hRcO⟩ := SacContractBalance.receive_bal_effect hRcS
  cases (SacContractBalance.read_congr_slot (hLive user) ▸ hU).symm.trans hRU
  have hVSp : SacContractBalance.read ctx.storage spent.store vault = .ok v0 := by
    rw [SacContractBalance.read_congr_slot (hSpO _ (hNeS hNe.symm)), SacContractBalance.read_congr_slot (hLive vault)]; exact hV
  cases hVSp.symm.trans hRV
  exact ⟨uMid, vPost, by simpa [← hRcEq, SacContractBalance.read_congr_slot (hRcO _ (hNeS hNe))] using hMidU,
    by simpa [← hRcEq] using hPostV, by omega⟩

theorem end_to_end_nonvacuous_witness :
    ∃ (st afterDep afterPause : LedgerState.State) (req : DepositReq) (shares : Nat),
      deposit st req = .ok (shares, afterDep) ∧ 0 < shares ∧
      previewRedeem shares (req.totalAssets + req.assets) (req.totalSupply + shares) req.offset ≤ req.assets ∧
      pause st req.vaultCtx = .ok ((), afterPause) := by
  let vId : Auth.ContractId := 10#256; let tId : Auth.ContractId := 20#256; let usr : BitVec 256 := 30#256
  let inv : Auth.Invocation RuntimeVal := ⟨vId, "op", []⟩
  let vCtx : LedgerState.Context := { storage := ⟨vId, fun _ => some .readWrite, 10, 10⟩, source := usr }
  let sCtx : LedgerState.Context :=
    { storage := ⟨tId, fun _ => some .readWrite, 10, 10⟩, ttlContext := ⟨(), fun _ => some .readWrite, 10, 10⟩, source := usr }
  let store : LedgerState.Store
    | ⟨10#256, .instance, .symbol _⟩ => some ⟨.address usr, none⟩
    | ⟨20#256, .instance, .vector [_]⟩ => some ⟨SacMetadata.encodeAsset .native, none⟩
    | ⟨20#256, .instance, .symbol _⟩ => some ⟨SacMetadata.encodeText (SacMetadata.text .native), none⟩
    | ⟨20#256, .persistent, .vector [_, .contractAddress 30#256]⟩ =>
        some ⟨SacContractBalance.encode ⟨5000, true, false⟩, some 900000⟩
    | ⟨20#256, .persistent, .vector [_, .contractAddress 10#256]⟩ =>
        some ⟨SacContractBalance.encode ⟨0, true, false⟩, some 900000⟩
    | _ => none
  let ttl : ContractTtl.State | ⟨(), .persistent, .instance 20#256⟩ => some ⟨.instance .stellarAsset, some 900000⟩ | _ => none
  let auth := { SourceAccountAuth.State.start usr inv [.node inv []] with frames := [inv, ⟨usr, "call", []⟩] }
  let st : LedgerState.State := { store, auth, contractTtl := ttl, events := #[], signedAuthorization := none }
  let authed := { st with auth := { auth with trackers := [⟨.node inv [], [[]], [⟨inv, some []⟩]⟩] } }
  let live := { authed with contractTtl := LedgerState.effectiveReferences store ttl }
  let s1 := Storage.updateSlot store ⟨tId, .persistent, SacContractBalance.key usr⟩
    (some ⟨SacContractBalance.encode ⟨4000, true, false⟩, some 900000⟩)
  let s2 := Storage.updateSlot s1 ⟨tId, .persistent, SacContractBalance.key vId⟩
    (some ⟨SacContractBalance.encode ⟨1000, true, false⟩, some 900000⟩)
  have hExt : StellarAsset.extend sCtx authed = .ok live := by
    simp [StellarAsset.extend, ContractTtl.extend_both_spec, ContractTtl.extend_instance_spec,
      Storage.extend_contract_data_ttl_spec, Storage.prepareTtl, Storage.enforce, Storage.Access.permits,
      Storage.TtlEntry.remaining, ContractTtl.extendCode, LedgerState.effectiveReferences, LedgerState.projectReferences,
      ContractTtl.slot, sCtx, authed, st, live, ttl, store, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.map, Except.mapError]; rfl
  have hRU : SacContractBalance.read sCtx.storage store usr = .ok (some ⟨5000, true, false⟩) := by
    simp [SacContractBalance.read, SacContractBalance.readRaw, SacContractBalance.readLedgerSlot, Storage.enforce,
      Storage.Access.permits, Storage.valueAt, Storage.Context.slot, SacContractBalance.key, sCtx, store, usr, tId,
      SacContractBalance.decode_encode ⟨5000, true, false⟩ ⟨by decide, by decide⟩, Bind.bind, Except.bind, Pure.pure, Except.pure, Option.mapM, Functor.map, Except.map, Except.mapError]
  have hSp : StellarAsset.spend sCtx live (.contract usr) 1000 = .ok { live with store := s1 } := by
    have hA (f) := SacContractBalance.authorized_present sCtx.storage store usr f _ hRU
    change Except.map (fun s => { live with store := s }) ((do unless ← SacContractBalance.authorized sCtx.storage store usr _ do throw (.hostError 0 11)) >>=
      fun _ => do match ← SacContractBalance.read sCtx.storage store usr with
        | none => if (1000 : Int) > 0 then throw (.hostError 0 10) else return store
        | some v => if v.amount < 1000 then throw (.hostError 0 10) else if SacContractBalance.Fits (v.amount - 1000) then
            (Storage.putContractData sCtx.storage store .persistent (SacContractBalance.key usr)
              (SacContractBalance.encode { v with amount := v.amount - 1000 })).mapError HostError.ofStorageError >>=
              fun u => SacContractBalance.extend sCtx.storage sCtx.time u usr else throw (.hostError 0 12)) = .ok { live with store := s1 }
    simp only [hA, hRU, show ¬ (5000 : Int) < 1000 by decide, show SacContractBalance.Fits (5000 - 1000) from ⟨by decide, by decide⟩, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure]
    simp [Storage.putContractData, SacContractBalance.extend, Storage.extend_contract_data_ttl_spec, Storage.prepareTtl,
      Storage.enforce, Storage.Access.permits, Storage.TtlEntry.remaining, Storage.Context.slot, SacContractBalance.key,
      sCtx, store, s1, usr, tId, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.map, Except.mapError]; rfl
  have hRV : SacContractBalance.read sCtx.storage s1 vId = .ok (some ⟨0, true, false⟩) := by
    simp [SacContractBalance.read, SacContractBalance.readRaw, SacContractBalance.readLedgerSlot, Storage.enforce,
      Storage.Access.permits, Storage.valueAt, Storage.Context.slot, Storage.updateSlot, SacContractBalance.key, sCtx, store, s1, usr, vId, tId,
      SacContractBalance.decode_encode ⟨0, true, false⟩ ⟨by decide, by decide⟩, Bind.bind, Except.bind, Pure.pure, Except.pure, Option.mapM, Functor.map, Except.map, Except.mapError]
  have hRc : StellarAsset.receive sCtx { live with store := s1 } (.contract vId) 1000 = .ok { live with store := s2 } := by
    have hA (f) := SacContractBalance.authorized_present sCtx.storage s1 vId f _ hRV
    change Except.map (fun s => { live with store := s }) ((do unless ← SacContractBalance.authorized sCtx.storage s1 vId _ do throw (.hostError 0 11)) >>=
      fun _ => do { let v ← match ← SacContractBalance.read sCtx.storage s1 vId with
                      | none => (_ : Unit → Except HostError Bool) () |>.map fun fl => (⟨0, true, fl⟩ : _) | some v => pure v
                    if SacContractBalance.Fits (v.amount + 1000) then
                      (Storage.putContractData sCtx.storage s1 .persistent (SacContractBalance.key vId)
                        (SacContractBalance.encode { v with amount := v.amount + 1000 })).mapError HostError.ofStorageError >>=
                        fun u => SacContractBalance.extend sCtx.storage sCtx.time u vId else throw (.hostError 0 12) }) = .ok { live with store := s2 }
    simp only [hA, hRV, show SacContractBalance.Fits (0 + 1000) from ⟨by decide, by decide⟩, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure]
    simp [Storage.putContractData, SacContractBalance.extend, Storage.extend_contract_data_ttl_spec, Storage.prepareTtl,
      Storage.enforce, Storage.Access.permits, Storage.TtlEntry.remaining, Storage.Context.slot, Storage.updateSlot,
      SacContractBalance.key, sCtx, store, s1, s2, usr, vId, tId, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.map, Except.mapError]; rfl
  have ⟨evs, hEv⟩ : ∃ evs, StellarAsset.transferEvent sCtx { live with store := s2 } (.contract usr) (.contract vId) none 1000 = .ok evs := by
    have hAs : SacMetadata.asset sCtx.storage s2 = .ok .native := by
      simp [SacMetadata.asset, SacMetadata.read, Storage.getContractData, Storage.enforce, Storage.Access.permits,
        Storage.valueAt, Storage.Context.slot, Storage.updateSlot, SacMetadata.assetKey, sCtx, store, s1, s2, tId, SacMetadata.decode_encode_asset .native, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.mapError]
    have hMe : SacMetadata.metadata sCtx.storage s2 = .ok (SacMetadata.text .native) := by
      simp [SacMetadata.metadata, SacMetadata.read, Storage.getContractData, Storage.enforce, Storage.Access.permits,
        Storage.valueAt, Storage.Context.slot, Storage.updateSlot, SacMetadata.metadataKey, SacMetadata.symbolValue, sCtx, store, s1, s2, tId, SacMetadata.decode_encode_text, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.mapError]
    show ∃ evs, ((do
      let (ts, pl) ← if StellarAsset.Address.contract usr = StellarAsset.Address.contract vId then pure _
        else if ← (SacMetadata.asset sCtx.storage s2).bind (fun _ => pure false) then pure _
        else if ← (SacMetadata.asset sCtx.storage s2).bind (fun _ => pure false) then pure _ else pure _
      let m ← SacMetadata.metadata sCtx.storage s2
      return Events.record #[] sCtx.contractId (ts ++ [RuntimeVal.string m.name]) pl) : Except HostError _) = .ok evs
    simp [show (StellarAsset.Address.contract usr) ≠ .contract vId by decide, hAs, hMe, Bind.bind, Except.bind, Pure.pure, Except.pure]
  have hTr := StellarAsset.transfer_effect sCtx authed authed live _ _ _ _ none 1000 evs (by decide) rfl hExt hSp hRc hEv
  let req : DepositReq := ⟨usr, vId, 1000, 0, 0, 3, vCtx, sCtx⟩
  have ⟨afterDep, hDep⟩ : ∃ s, deposit st req = .ok (1000000, s) := by
    dsimp only [deposit, req, vCtx, previewDeposit]
    change ∃ s, (do
      let p ← StellarAsset.transfer sCtx authed (.contract usr) (.contract vId) none 1000
      let prev := (← getOpt vCtx.storage p.store .persistent sharesCodec usr).getD 0
      let s' ← (SDK.Storage.set vCtx.storage p.store .persistent sharesCodec usr (prev + 1000000)).mapError HostError.ofStorageError
      return (1000000, { p with store := s' })) = .ok (1000000, s)
    rw [hTr]; simp [getOpt, SDK.Storage.get, SDK.Storage.has, Storage.hasContractData, Storage.valueAt, SDK.Storage.set,
      Storage.putContractData, Storage.enforce, Storage.Access.permits, Storage.Context.slot, Storage.updateSlot,
      sharesCodec, vCtx, s2, s1, store, usr, vId, tId, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.mapError]
  exact ⟨st, afterDep, _, req, 1000000, hDep, by decide, deposit_redeem_no_free_money 1000 0 0 3, rfl⟩

#assert_module_standard_axioms
end OzVaultAudit
