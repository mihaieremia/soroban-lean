import SorobanLean.Host.SacAllowance
import SorobanLean.Host.SacContractBalance
import SorobanLean.Host.SacMetadata

namespace SorobanLean.Host.StellarAsset

open SorobanLean.Wasm (Trap)
open SacMetadata (symbolValue)

inductive Address where
  | account (id : BitVec 256)
  | contract (id : BitVec 256)
  deriving DecidableEq

def Address.value : Address → RuntimeVal
  | .account id => .address id
  | .contract id => .contractAddress id

def address : RuntimeVal → Except Trap Address
  | .address id => .ok (.account id)
  | .contractAddress id => .ok (.contract id)
  | _ => .error (.hostError 8 8)

def recipient : RuntimeVal → Except Trap (Address × Option (BitVec 64))
  | .muxedAccount id mux => .ok (.account id, some mux)
  | .muxedContract id mux => .ok (.contract id, some mux)
  | value => (address value).map (·, none)

def intValue (value : Int) : RuntimeVal := .int128 .signed (BitVec.ofInt 128 value)

def amount : RuntimeVal → Except Trap Int
  | .int128 .signed raw => .ok raw.toInt
  | _ => .error (.hostError 8 8)

def classicContext (ctx : GuestLedger.Context) : SacClassic.Context :=
  ctx.classic.getD { sequence := ctx.time.sequence }

def extend (ctx : GuestLedger.Context) (state : GuestLedger.State) :
    Except Trap GuestLedger.State := do
  let refs := GuestExecutableStorage.effectiveReferences state.store state.contractTtl
  let lifecycle ← (ContractTtl.extendBoth ctx.ttlContext refs ctx.time ctx.contractId
    (6 * 17280) (7 * 17280)).mapError GuestContractTtl.errorTrap
  return { state with contractTtl := lifecycle }

abbrev Authorize := GuestLedger.State → Address → Except Trap GuestLedger.State

def authorize (state : GuestLedger.State) (sender : Address) : Except Trap GuestLedger.State := do
  let auth ← (match sender with
    | .account id => SourceAccountAuth.authorize state.auth id .current
    | .contract id => SourceAccountAuth.authorizeContract state.auth id .current).mapError
      GuestAuth.authTrap
  return { state with auth }

private def withAsset (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (run : ContractId.Asset → Except Trap α) : Except Trap α :=
  (SacMetadata.asset ctx.storage state.store).bind run

private def policy (check : SacClassic.Context → ContractId.Asset → SacClassic.State → Except Trap Bool)
    (ctx : GuestLedger.Context) (state : GuestLedger.State) : Unit → Except Trap Bool :=
  fun _ => withAsset ctx state fun asset => check (classicContext ctx) asset state.classic

def balance (ctx : GuestLedger.Context) (state : GuestLedger.State) :
    Address → Except Trap (Int × GuestLedger.State)
  | .account id => withAsset ctx state fun asset =>
    (SacClassic.balance (classicContext ctx) asset state.classic id).map (·, state)
  | .contract id => (SacContractBalance.balance ctx.storage ctx.time state.store id).map
    fun (value, store) => (value, { state with store })

def authorized (ctx : GuestLedger.Context) (state : GuestLedger.State) : Address → Except Trap Bool
  | .account id => withAsset ctx state fun asset =>
    SacClassic.authorized (classicContext ctx) asset state.classic id
  | .contract id =>
    SacContractBalance.authorized ctx.storage state.store id (policy SacClassic.authRequired ctx state)

private def updateClassic (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (asset : ContractId.Asset) (id : BitVec 256) (quantity delta : Int) :
    Except Trap GuestLedger.State := do
  if quantity > SacClassic.maxI64 then throw SacClassic.amountOverflow
  let classic ← SacClassic.applyDelta (classicContext ctx) asset state.classic id delta
  return { state with classic }

private def applyClassic (ctx : GuestLedger.Context) (state : GuestLedger.State) (id : BitVec 256)
    (quantity delta : Int) : Except Trap GuestLedger.State :=
  withAsset ctx state fun asset => do
    unless ← SacClassic.authorized (classicContext ctx) asset state.classic id do
      throw (.hostError 0 11)
    updateClassic ctx state asset id quantity delta

def spend (ctx : GuestLedger.Context) (state : GuestLedger.State) (sender : Address) (quantity : Int) :
    Except Trap GuestLedger.State :=
  match sender with
  | .account id => applyClassic ctx state id quantity (-quantity)
  | .contract id =>
    (SacContractBalance.spend ctx.storage ctx.time state.store id quantity
      (policy SacClassic.authRequired ctx state)).map fun store => { state with store }

def receive (ctx : GuestLedger.Context) (state : GuestLedger.State) (destination : Address) (quantity : Int) :
    Except Trap GuestLedger.State :=
  match destination with
  | .account id => applyClassic ctx state id quantity quantity
  | .contract id =>
    (SacContractBalance.receive ctx.storage ctx.time state.store id quantity
      (policy SacClassic.authRequired ctx state) (policy SacClassic.clawbackEnabled ctx state)).map
      fun store => { state with store }

private def spendIgnoringAuthorization (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (sender : Address) (quantity : Int) : Except Trap GuestLedger.State :=
  match sender with
  | .account id => withAsset ctx state fun asset => updateClassic ctx state asset id quantity (-quantity)
  | .contract id => (SacContractBalance.spendWithoutAuthorization ctx.storage ctx.time state.store
      id quantity).map fun store => { state with store }

private def isIssuer (ctx : GuestLedger.Context) (state : GuestLedger.State) (who : Address) :
    Except Trap Bool :=
  withAsset ctx state fun asset =>
    pure (match who with | .account id => SacClassic.isIssuer asset id | .contract _ => false)

def amountData (quantity : Int) : Option (BitVec 64) → RuntimeVal
  | none => intValue quantity
  | some id => .map [(symbolValue "amount", intValue quantity), (symbolValue "to_muxed_id", .u64 id)]

private def event (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (topics : List RuntimeVal) (payload : RuntimeVal) : Except Trap GuestEvents.Buffer := do
  let metadata ← SacMetadata.metadata ctx.storage state.store
  return GuestEvents.record state.events ctx.contractId (topics ++ [.string metadata.name]) payload

private def emit (ctx : GuestLedger.Context) (state : GuestLedger.State) (tag : String)
    (addresses : List RuntimeVal) (payload : RuntimeVal) : Except Trap GuestLedger.State := do
  let events ← event ctx state (symbolValue tag :: addresses) payload
  return { state with events }

def transferEvent (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (sender destination : Address) (mux : Option (BitVec 64)) (quantity : Int) : Except Trap GuestEvents.Buffer := do
  let data := amountData quantity mux
  let transfer := ([symbolValue "transfer", sender.value, destination.value], data)
  let (topics, payload) ←
    if sender = destination then pure transfer
    else if ← isIssuer ctx state sender then pure ([symbolValue "mint", destination.value], data)
    else if ← isIssuer ctx state destination then pure ([symbolValue "burn", sender.value], intValue quantity)
    else pure transfer
  event ctx state topics payload

private def moveBalances (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (sender destination : Address) (mux : Option (BitVec 64)) (quantity : Int) :
    Except Trap GuestLedger.State := do
  let spent ← spend ctx state sender quantity
  let received ← receive ctx spent destination quantity
  let events ← transferEvent ctx received sender destination mux quantity
  return { received with events }

def transfer (ctx : GuestLedger.Context) (state : GuestLedger.State) (sender destination : Address)
    (mux : Option (BitVec 64)) (quantity : Int) (check : Authorize := authorize) :
    Except Trap GuestLedger.State := do
  if quantity < 0 then throw (.hostError 0 8)
  let checked ← check state sender
  let live ← extend ctx checked
  moveBalances ctx live sender destination mux quantity

def allowance (ctx : GuestLedger.Context) (state : GuestLedger.State) (owner spender : Address) :
    Except Trap (Int × GuestLedger.State) := do
  let live ← extend ctx state
  let quantity ← SacAllowance.read ctx.storage ctx.time live.store owner.value spender.value
  return (quantity, live)

def approve (ctx : GuestLedger.Context) (state : GuestLedger.State) (owner spender : Address)
    (quantity : Int) (liveUntil : UInt32) (check : Authorize := authorize) :
    Except Trap GuestLedger.State := do
  if quantity < 0 then throw (.hostError 0 8)
  let checked ← check state owner
  let live ← extend ctx checked
  let store ← SacAllowance.write ctx.storage ctx.time live.store owner.value spender.value quantity liveUntil
  emit ctx { live with store } "approve" [owner.value, spender.value]
    (.vector [intValue quantity, .u32 liveUntil.toBitVec])

private def deductAllowance (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (owner spender : Address) (quantity : Int) : Except Trap GuestLedger.State := do
  let store ← SacAllowance.spend ctx.storage ctx.time state.store owner.value spender.value quantity
  return { state with store }

def transferFrom (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (spender owner destination : Address) (quantity : Int) (check : Authorize := authorize) :
    Except Trap GuestLedger.State := do
  if quantity < 0 then throw (.hostError 0 8)
  let checked ← check state spender
  let live ← extend ctx checked
  let delegated ← deductAllowance ctx live owner spender quantity
  moveBalances ctx delegated owner destination none quantity

private def rejectIssuer (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (who : Address) : Except Trap Unit := do
  if ← isIssuer ctx state who then throw (.hostError 0 2)

/-- Burn directly or spend an allowance first, according to the entry point. -/
def burn (ctx : GuestLedger.Context) (state : GuestLedger.State) (owner : Address)
    (spender : Option Address) (quantity : Int) (check : Authorize := authorize) :
    Except Trap GuestLedger.State := do
  if quantity < 0 then throw (.hostError 0 8)
  let asset ← SacMetadata.asset ctx.storage state.store
  if asset = .native then throw (.hostError 0 2)
  rejectIssuer ctx state owner
  let checked ← check state (spender.getD owner)
  let live ← extend ctx checked
  let delegated ← match spender with
    | none => pure live
    | some delegate => deductAllowance ctx live owner delegate quantity
  let debited ← spend ctx delegated owner quantity
  emit ctx debited "burn" [owner.value] (intValue quantity)

private def authorizeAdmin (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (check : Authorize := authorize) :
    Except Trap (Address × GuestLedger.State) := do
  let admin ← address (← SacMetadata.administrator ctx.storage state.store)
  return (admin, ← check state admin)

def mint (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (destination : Address) (quantity : Int) (check : Authorize := authorize) :
    Except Trap GuestLedger.State := do
  if quantity < 0 then throw (.hostError 0 8)
  rejectIssuer ctx state destination
  let (_, checked) ← authorizeAdmin ctx state check
  let live ← extend ctx checked
  let credited ← receive ctx live destination quantity
  emit ctx credited "mint" [destination.value] (intValue quantity)

private def checkClawbackable (ctx : GuestLedger.Context) (state : GuestLedger.State) :
    Address → Except Trap Unit
  | .account id => withAsset ctx state fun asset =>
    SacClassic.checkClawbackable (classicContext ctx) asset state.classic id
  | .contract id => SacContractBalance.checkClawbackable ctx.storage state.store id

def clawback (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (owner : Address) (quantity : Int) (check : Authorize := authorize) :
    Except Trap GuestLedger.State := do
  if quantity < 0 then throw (.hostError 0 8)
  checkClawbackable ctx state owner
  rejectIssuer ctx state owner
  let (_, checked) ← authorizeAdmin ctx state check
  let live ← extend ctx checked
  let debited ← spendIgnoringAuthorization ctx live owner quantity
  emit ctx debited "clawback" [owner.value] (intValue quantity)

def setAdmin (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (successor : Address) (check : Authorize := authorize) : Except Trap GuestLedger.State := do
  let (admin, checked) ← authorizeAdmin ctx state check
  let live ← extend ctx checked
  let store ← (Storage.putContractData ctx.storage live.store .instance SacMetadata.adminKey
    ⟨successor.value, none⟩).mapError GuestStorage.errorTrap
  emit ctx { live with store } "set_admin" [admin.value] successor.value

def setAuthorized (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (owner : Address) (flag : Bool) (check : Authorize := authorize) : Except Trap GuestLedger.State := do
  let (_, checked) ← authorizeAdmin ctx state check
  let live ← extend ctx checked
  unless flag do
    unless ← policy SacClassic.authRevocable ctx live () do throw (.hostError 0 2)
  let updated ← match owner with
    | .account id => withAsset ctx live fun asset => do
      let classic ← SacClassic.setAuthorized (classicContext ctx) asset live.classic id flag
      return { live with classic }
    | .contract id =>
      (SacContractBalance.setAuthorized ctx.storage ctx.time live.store id flag
        (policy SacClassic.clawbackEnabled ctx live)).map fun store => { live with store }
  emit ctx updated "set_authorized" [owner.value] (.bool flag)

def trust (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (owner : Address) (check : Authorize := authorize) : Except Trap GuestLedger.State := do
  let live ← extend ctx state
  match owner with
  | .contract _ => return live
  | .account id =>
    let asset ← SacMetadata.asset ctx.storage live.store
    let classic := classicContext ctx
    if ← SacClassic.trustRequired classic asset live.classic id then
      let checked ← check live owner
      let classic ← SacClassic.createTrustline classic asset checked.classic id
      return { checked with classic }
    else return live

private def validCode (width code : Nat) : Bool :=
  let bytes := (ScValEncode.writeBE width code).data.toList
  let used := bytes.takeWhile (· != 0)
  let alphanumeric := fun (byte : UInt8) =>
    (48 ≤ byte && byte ≤ 57) || (65 ≤ byte && byte ≤ 90) || (97 ≤ byte && byte ≤ 122)
  !used.isEmpty && (width = 4 || 4 < used.length) && used.all alphanumeric &&
    (bytes.drop used.length).all (· == 0)

def validAsset : ContractId.Asset → Bool
  | .native => true
  | .credit4 code _ => validCode 4 code.toNat
  | .credit12 code _ => validCode 12 code.toNat

def initAsset (ctx : GuestLedger.Context) (state : GuestLedger.State) (bytes : ByteArray) :
    Except Trap GuestLedger.State := do
  let initialized ← (Storage.hasContractData ctx.storage state.store .instance SacMetadata.assetKey)
    |>.mapError GuestStorage.errorTrap
  if initialized then throw (.hostError 0 3)
  let asset ← (ContractId.decodeAsset bytes).mapError GuestXdr.errorTrap
  unless validAsset asset do throw (.hostError 8 2)
  let some ledger := ctx.ledgerInfo | throw (.hostError 2 7)
  unless ctx.contractId = ContractId.derive ledger.networkId (.fromAsset asset) do throw (.hostError 2 7)
  let mut store := state.store
  for (key, value) in SacMetadata.initialData asset do
    store ← (Storage.putContractData ctx.storage store .instance key ⟨value, none⟩)
      |>.mapError GuestStorage.errorTrap
  return { state with store }

def invoke (ctx : GuestLedger.Context) (state : GuestLedger.State) (name : String)
    (args : List RuntimeVal) (check : Authorize := authorize) :
    Except Trap (RuntimeVal × GuestLedger.State) :=
  match name, args with
  | "transfer", [sender, destination, raw] => do
    let sender ← address sender
    let (destination, mux) ← recipient destination
    let value ← amount raw
    return (.void, ← transfer ctx state sender destination mux value check)
  | "balance", [who] => do
    let who ← address who
    let live ← extend ctx state
    let (value, next) ← balance ctx live who
    return (intValue value, next)
  | "authorized", [who] => do
    let who ← address who
    let live ← extend ctx state
    return (.bool (← authorized ctx live who), live)
  | "decimals", [] => .ok (.u32 SacMetadata.decimals, state)
  | "name", [] => (SacMetadata.metadata ctx.storage state.store).map fun text => (.string text.name, state)
  | "symbol", [] => (SacMetadata.metadata ctx.storage state.store).map fun text => (.string text.symbol, state)
  | "admin", [] => (SacMetadata.administrator ctx.storage state.store).map (·, state)
  | "init_asset", [value] => do
    let .bytes bytes := value | throw (.hostError 8 8)
    return (.void, ← initAsset ctx state bytes)
  | "allowance", [owner, spender] => do
    let (quantity, next) ← allowance ctx state (← address owner) (← address spender)
    return (intValue quantity, next)
  | "approve", [owner, spender, quantity, expiration] => do
    let owner ← address owner
    let spender ← address spender
    let value ← amount quantity
    let .u32 liveUntil := expiration | throw (.hostError 8 8)
    return (.void, ← approve ctx state owner spender value ⟨liveUntil⟩ check)
  | "transfer_from", [spender, owner, destination, quantity] => do
    return (.void, ← transferFrom ctx state (← address spender) (← address owner)
      (← address destination) (← amount quantity) check)
  | "burn", [owner, quantity] => do
    return (.void, ← burn ctx state (← address owner) none (← amount quantity) check)
  | "burn_from", [spender, owner, quantity] => do
    let delegate ← address spender
    return (.void, ← burn ctx state (← address owner) (some delegate) (← amount quantity) check)
  | "mint", [destination, quantity] => do
    return (.void, ← mint ctx state (← address destination) (← amount quantity) check)
  | "clawback", [owner, quantity] => do
    return (.void, ← clawback ctx state (← address owner) (← amount quantity) check)
  | "set_admin", [successor] => do
    return (.void, ← setAdmin ctx state (← address successor) check)
  | "set_authorized", [owner, flag] => do
    let owner ← address owner
    let .bool flag := flag | throw (.hostError 8 8)
    return (.void, ← setAuthorized ctx state owner flag check)
  | "trust", [owner] => do
    return (.void, ← trust ctx state (← address owner) check)
  | "transfer", _ | "balance", _ | "authorized", _ | "decimals", _
  | "name", _ | "symbol", _ | "admin", _ | "init_asset", _ => .error (.hostError 2 9)
  | "allowance", _ | "approve", _ | "transfer_from", _ | "burn", _ | "burn_from", _
  | "mint", _ | "clawback", _ | "set_authorized", _ | "set_admin", _ | "trust", _ =>
    .error (.hostError 2 9)
  | _, _ => .error (.hostError 8 2)

theorem transfer_negative (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (sender destination : Address) (mux : Option (BitVec 64)) (quantity : Int) (negative : quantity < 0) :
    transfer ctx state sender destination mux quantity = .error (.hostError 0 8) := by
  simp [transfer, negative, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

theorem transfer_effect (ctx : GuestLedger.Context) (state checked live spent received : GuestLedger.State)
    (sender destination : Address) (mux : Option (BitVec 64)) (quantity : Int) (events : GuestEvents.Buffer)
    (nonnegative : 0 ≤ quantity) (authentication : authorize state sender = .ok checked)
    (ttl : extend ctx checked = .ok live) (debit : spend ctx live sender quantity = .ok spent)
    (credit : receive ctx spent destination quantity = .ok received)
    (emitted : transferEvent ctx received sender destination mux quantity = .ok events) :
    transfer ctx state sender destination mux quantity = .ok { received with events } := by
  simp [transfer, moveBalances, Int.not_lt.mpr nonnegative, authentication, ttl, debit, credit, emitted,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem successfulBind {act : Except ε α} {next : α → Except ε β} {value : β}
    (success : act >>= next = .ok value) :
    ∃ observed, act = .ok observed ∧ next observed = .ok value := by
  cases act with
  | error error => cases success
  | ok observed => exact ⟨observed, rfl, success⟩

private theorem apply_classic_preserves_fields {ctx before after id quantity delta}
    (success : applyClassic ctx before id quantity delta = .ok after) :
    after.store = before.store ∧ after.signedAuthorization = before.signedAuthorization := by
  simp only [applyClassic, withAsset, updateClassic, Bind.bind, Except.bind, Pure.pure, Except.pure] at success
  repeat' first | contradiction | split at success
  cases success
  exact ⟨rfl, rfl⟩

private theorem apply_classic_preserves_store {ctx before after id quantity delta}
    (success : applyClassic ctx before id quantity delta = .ok after) : after.store = before.store :=
  (apply_classic_preserves_fields success).1

private theorem extended_signed_authorization {ctx before after}
    (ran : extend ctx before = .ok after) : after.signedAuthorization = before.signedAuthorization := by
  unfold extend at ran
  obtain ⟨_, _, done⟩ := successfulBind ran
  cases done
  rfl

private theorem mapped_store_preserves_signed_authorization {state after : GuestLedger.State}
    {changeStore : Except Trap GuestLedger.FrameStore}
    (ran : changeStore.map (fun store => { state with store }) = .ok after) :
    after.signedAuthorization = state.signedAuthorization := by
  cases changeStore <;> cases ran
  rfl

/-- Only the authorization callback can change signed authorization
during a successful transfer. Balance, TTL and event updates preserve it. -/
theorem transfer_signed_authorization {ctx before after sender destination mux quantity check}
    (ran : transfer ctx before sender destination mux quantity check = .ok after) :
    ∃ checked, check before sender = .ok checked ∧ after.signedAuthorization = checked.signedAuthorization := by
  unfold transfer at ran
  split at ran
  · contradiction
  · obtain ⟨checked, authorized, ran⟩ := successfulBind ran
    obtain ⟨live, extended, ran⟩ := successfulBind ran
    unfold moveBalances at ran
    obtain ⟨spent, debit, ran⟩ := successfulBind ran
    obtain ⟨received, credit, ran⟩ := successfulBind ran
    obtain ⟨_, _, done⟩ := successfulBind ran
    cases done
    have debitFrame : spent.signedAuthorization = live.signedAuthorization := by
      cases sender with
      | account _ => exact (apply_classic_preserves_fields debit).2
      | contract _ => exact mapped_store_preserves_signed_authorization debit
    have creditFrame : received.signedAuthorization = spent.signedAuthorization := by
      cases destination with
      | account _ => exact (apply_classic_preserves_fields credit).2
      | contract _ => exact mapped_store_preserves_signed_authorization credit
    exact ⟨checked, authorized, creditFrame.trans (debitFrame.trans (extended_signed_authorization extended))⟩

private theorem extend_preserves_store {ctx before after}
    (success : extend ctx before = .ok after) : after.store = before.store := by
  unfold extend at success
  obtain ⟨_, _, projected⟩ := successfulBind success
  cases projected
  rfl

theorem authorize_preserves_store {before after sender}
    (success : authorize before sender = .ok after) : after.store = before.store := by
  unfold authorize at success
  obtain ⟨_, _, projected⟩ := successfulBind success
  cases projected
  rfl

/-- A successful transfer changes only SAC balance slots and any effects
of the supplied authentication callback. -/
theorem transfer_preserves_other_slots_of_authorize {ctx before after sender destination mux quantity check}
    (success : transfer ctx before sender destination mux quantity check = .ok after)
    (slot : Storage.Slot Auth.ContractId RuntimeVal)
    (outside : ∀ owner, slot ≠ ctx.storage.slot .persistent (SacContractBalance.key owner))
    (authFrame : ∀ checked, check before sender = .ok checked → checked.store slot = before.store slot) :
    after.store slot = before.store slot := by
  unfold transfer at success
  split at success
  · contradiction
  · obtain ⟨checked, authorized, success⟩ := successfulBind success
    obtain ⟨live, extended, success⟩ := successfulBind success
    unfold moveBalances at success
    obtain ⟨spent, debit, success⟩ := successfulBind success
    obtain ⟨received, credit, success⟩ := successfulBind success
    obtain ⟨_, _, success⟩ := successfulBind success
    simp only [Pure.pure, Except.pure, Except.ok.injEq] at success
    subst after
    have ttlFrame := extend_preserves_store extended
    have debitFrame : spent.store slot = live.store slot := by
      cases sender with
      | account id => rw [apply_classic_preserves_store debit]
      | contract id =>
        simp only [spend] at debit
        cases executed : SacContractBalance.spend ctx.storage ctx.time live.store id quantity
            (policy SacClassic.authRequired ctx live) with
        | error error => simp [Except.map, executed] at debit
        | ok store =>
          simp [Except.map, executed] at debit
          subst spent
          exact SacContractBalance.spend_preserves_other_slot _ _ _ _ _ _ _ executed slot (outside id)
    have creditFrame : received.store slot = spent.store slot := by
      cases destination with
      | account id => rw [apply_classic_preserves_store credit]
      | contract id =>
        simp only [receive] at credit
        cases executed : SacContractBalance.receive ctx.storage ctx.time spent.store id quantity
            (policy SacClassic.authRequired ctx spent) (policy SacClassic.clawbackEnabled ctx spent) with
        | error error => simp [Except.map, executed] at credit
        | ok store =>
          simp [Except.map, executed] at credit
          subst received
          exact SacContractBalance.receive_preserves_other_slot _ _ _ _ _ _ _ _ executed slot (outside id)
    exact creditFrame.trans (debitFrame.trans (by rw [ttlFrame, authFrame checked authorized]))

theorem transfer_preserves_other_slots {ctx before after sender destination mux quantity}
    (success : transfer ctx before sender destination mux quantity = .ok after)
    (slot : Storage.Slot Auth.ContractId RuntimeVal)
    (outside : ∀ owner, slot ≠ ctx.storage.slot .persistent (SacContractBalance.key owner)) :
    after.store slot = before.store slot :=
  transfer_preserves_other_slots_of_authorize success slot outside fun _ checked => by
    rw [authorize_preserves_store checked]

theorem spend_native_existing (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (who : BitVec 256) (entry : SacClassic.Account) (quantity : Int) (bounds : Int × Int)
    (asset : SacMetadata.asset ctx.storage state.store = .ok .native)
    (quantityFits : quantity ≤ SacClassic.maxI64) (debitFits : SacClassic.fitsI64 (-quantity))
    (write : (classicContext ctx).footprint (.account who) = some .readWrite)
    (found : state.classic.accounts who = some entry)
    (limits : SacClassic.accountBounds (classicContext ctx) entry = .ok bounds)
    (within : SacClassic.fitsI64 (entry.balance - quantity) ∧
      bounds.1 ≤ entry.balance - quantity ∧ entry.balance - quantity ≤ bounds.2) :
    spend ctx state (.account who) quantity = .ok { state with
      classic := state.classic.putAccount who { entry with balance := entry.balance - quantity } } := by
  have changed := SacClassic.native_account_changed (classicContext ctx) state.classic who
    entry (-quantity) bounds debitFits write found limits (by simpa [Int.sub_eq_add_neg] using within)
  simp [spend, applyClassic, updateClassic, withAsset, asset, SacClassic.authorized, SacClassic.issuer,
    Int.not_lt.mpr quantityFits, changed, Bind.bind, Except.bind, Pure.pure, Except.pure,
    Int.sub_eq_add_neg]

theorem invoke_balance (ctx : GuestLedger.Context) (state live next : GuestLedger.State)
    (who : Address) (value : Int) (extension : extend ctx state = .ok live)
    (read : balance ctx live who = .ok (value, next)) :
    invoke ctx state "balance" [who.value] = .ok (intValue value, next) := by
  cases who <;> simp [invoke, Address.value, address, extension, read, Bind.bind, Except.bind,
    Pure.pure, Except.pure]

theorem invoke_authorized (ctx : GuestLedger.Context) (state live : GuestLedger.State)
    (who : Address) (value : Bool) (extension : extend ctx state = .ok live)
    (allowed : authorized ctx live who = .ok value) :
    invoke ctx state "authorized" [who.value] = .ok (.bool value, live) := by
  cases who <;> simp [invoke, Address.value, address, extension, allowed, Bind.bind, Except.bind,
    Pure.pure, Except.pure]

theorem invoke_decimals (ctx : GuestLedger.Context) (state : GuestLedger.State) :
    invoke ctx state "decimals" [] = .ok (.u32 7, state) := rfl

theorem invoke_name (ctx : GuestLedger.Context) (state : GuestLedger.State) (text : SacMetadata.Text)
    (decoded : SacMetadata.metadata ctx.storage state.store = .ok text) :
    invoke ctx state "name" [] = .ok (.string text.name, state) := by
  simp [invoke, decoded, Except.map]

theorem invoke_symbol (ctx : GuestLedger.Context) (state : GuestLedger.State) (text : SacMetadata.Text)
    (decoded : SacMetadata.metadata ctx.storage state.store = .ok text) :
    invoke ctx state "symbol" [] = .ok (.string text.symbol, state) := by
  simp [invoke, decoded, Except.map]

theorem invoke_admin (ctx : GuestLedger.Context) (state : GuestLedger.State) :
    invoke ctx state "admin" [] = (SacMetadata.administrator ctx.storage state.store).map
      (·, state) := by
  rfl

theorem initialize_already (ctx : GuestLedger.Context) (state : GuestLedger.State) (bytes : ByteArray)
    (present : Storage.hasContractData ctx.storage state.store .instance SacMetadata.assetKey = .ok true) :
    initAsset ctx state bytes = .error (.hostError 0 3) := by
  simp [initAsset, present, Except.mapError, Bind.bind, Except.bind, throw,
    throwThe, MonadExceptOf.throw]

theorem initialize_invalid_code (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (bytes : ByteArray) (asset : ContractId.Asset)
    (missing : Storage.hasContractData ctx.storage state.store .instance SacMetadata.assetKey = .ok false)
    (decoded : ContractId.decodeAsset bytes = .ok asset) (invalid : validAsset asset = false) :
    initAsset ctx state bytes = .error (.hostError 8 2) := by
  simp [initAsset, missing, decoded, invalid, Except.mapError, Bind.bind, Except.bind, throw,
    throwThe, MonadExceptOf.throw]

theorem allowance_effect (ctx : GuestLedger.Context) (state live : GuestLedger.State)
    (owner spender : Address) (quantity : Int) (extended : extend ctx state = .ok live)
    (read : SacAllowance.read ctx.storage ctx.time live.store owner.value spender.value = .ok quantity) :
    allowance ctx state owner spender = .ok (quantity, live) := by
  simp [allowance, extended, read, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem approve_effect (ctx : GuestLedger.Context) (state checked live : GuestLedger.State)
    (owner spender : Address) (quantity : Int) (liveUntil : UInt32)
    (store : GuestLedger.FrameStore) (metadata : SacMetadata.Text) (nonnegative : 0 ≤ quantity)
    (authorized : authorize state owner = .ok checked) (extended : extend ctx checked = .ok live)
    (written : SacAllowance.write ctx.storage ctx.time live.store owner.value spender.value
      quantity liveUntil = .ok store)
    (name : SacMetadata.metadata ctx.storage store = .ok metadata) :
    let topics := [symbolValue "approve", owner.value, spender.value, .string metadata.name]
    let payload := .vector [intValue quantity, .u32 liveUntil.toBitVec]
    approve ctx state owner spender quantity liveUntil = .ok
      { live with store, events := GuestEvents.record live.events ctx.contractId topics payload } := by
  simp [approve, Int.not_lt.mpr nonnegative, authorized, extended, written, emit, event, name,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem transfer_from_requires_spender (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (spender owner destination : Address) (quantity : Int) (trap : Trap)
    (nonnegative : 0 ≤ quantity) (denied : authorize state spender = .error trap) :
    transferFrom ctx state spender owner destination quantity = .error trap := by
  simp [transferFrom, Int.not_lt.mpr nonnegative, denied, Bind.bind, Except.bind]

theorem transfer_from_effect (ctx : GuestLedger.Context)
    (state checked live debited received : GuestLedger.State)
    (spender owner destination : Address) (quantity : Int)
    (allowanceStore : GuestLedger.FrameStore) (events : GuestEvents.Buffer)
    (nonnegative : 0 ≤ quantity) (authenticated : authorize state spender = .ok checked)
    (extended : extend ctx checked = .ok live)
    (deducted : SacAllowance.spend ctx.storage ctx.time live.store owner.value spender.value
      quantity = .ok allowanceStore)
    (spent : spend ctx { live with store := allowanceStore } owner quantity = .ok debited)
    (credited : receive ctx debited destination quantity = .ok received)
    (emitted : transferEvent ctx received owner destination none quantity = .ok events) :
    transferFrom ctx state spender owner destination quantity = .ok { received with events } := by
  simp [transferFrom, deductAllowance, moveBalances, Int.not_lt.mpr nonnegative, authenticated,
    extended, deducted, spent, credited, emitted, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem burn_native_denied (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (owner : Address) (delegate : Option Address) (quantity : Int)
    (nonnegative : 0 ≤ quantity) (asset : SacMetadata.asset ctx.storage state.store = .ok .native) :
    burn ctx state owner delegate quantity = .error (.hostError 0 2) := by
  simp [burn, Int.not_lt.mpr nonnegative, asset, Bind.bind, Except.bind, throw,
    throwThe, MonadExceptOf.throw]

theorem mint_negative (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (destination : Address) (quantity : Int) (negative : quantity < 0) :
    mint ctx state destination quantity = .error (.hostError 0 8) := by
  simp [mint, negative, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

theorem mint_rejects_issuer (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (asset : ContractId.Asset) (issuer : BitVec 256) (quantity : Int)
    (nonnegative : 0 ≤ quantity) (loaded : SacMetadata.asset ctx.storage state.store = .ok asset)
    (isIssuer : SacClassic.isIssuer asset issuer = true) :
    mint ctx state (.account issuer) quantity = .error (.hostError 0 2) := by
  simp [mint, Int.not_lt.mpr nonnegative, rejectIssuer, StellarAsset.isIssuer, withAsset, loaded, isIssuer,
    Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

theorem clawback_ineligible (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (owner : Address) (quantity : Int) (trap : Trap)
    (nonnegative : 0 ≤ quantity) (ineligible : checkClawbackable ctx state owner = .error trap) :
    clawback ctx state owner quantity = .error trap := by
  simp [clawback, Int.not_lt.mpr nonnegative, ineligible, Bind.bind, Except.bind]

private theorem authorizeAdmin_denied (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (admin : Address) (trap : Trap)
    (loaded : SacMetadata.administrator ctx.storage state.store = .ok admin.value)
    (denied : authorize state admin = .error trap) :
    authorizeAdmin ctx state = .error trap := by
  cases admin <;> simp [authorizeAdmin, loaded, Address.value, address, denied, Bind.bind, Except.bind]

theorem set_admin_denied (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (admin successor : Address) (trap : Trap)
    (loaded : SacMetadata.administrator ctx.storage state.store = .ok admin.value)
    (denied : authorize state admin = .error trap) :
    setAdmin ctx state successor = .error trap := by
  simp [setAdmin, authorizeAdmin_denied ctx state admin trap loaded denied, Bind.bind, Except.bind]

theorem set_admin_writes_successor (ctx : GuestLedger.Context)
    (state checked live next : GuestLedger.State) (admin successor : Address)
    (loaded : SacMetadata.administrator ctx.storage state.store = .ok admin.value)
    (authenticated : authorize state admin = .ok checked)
    (extended : extend ctx checked = .ok live)
    (success : setAdmin ctx state successor = .ok next) :
    SacMetadata.administrator ctx.storage next.store = .ok successor.value := by
  have adminChecked : authorizeAdmin ctx state = .ok (admin, checked) := by
    cases admin <;> simp [authorizeAdmin, loaded, authenticated, Address.value, address,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  cases wrote : Storage.putContractData ctx.storage live.store .instance SacMetadata.adminKey
      ⟨successor.value, none⟩ with
  | error failure =>
    simp [setAdmin, adminChecked, extended, wrote, Except.mapError, Bind.bind, Except.bind] at success
  | ok store =>
    cases emitted : event ctx { live with store } [symbolValue "set_admin", admin.value]
        successor.value with
    | error failure =>
      simp [setAdmin, adminChecked, extended, wrote, emit, emitted, Except.mapError,
        Bind.bind, Except.bind] at success
    | ok events =>
      simp [setAdmin, adminChecked, extended, wrote, emit, emitted, Except.mapError,
        Bind.bind, Except.bind, Pure.pure, Except.pure] at success
      subst next
      have written := (Storage.put_contract_data_effect _ _ _ _ _ _ wrote).1
      cases successor <;> simp [SacMetadata.administrator, SacMetadata.read,
        Storage.getContractData, Storage.enforce_instance, written, Address.value,
        Except.mapError, Except.map, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem set_authorized_denied (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (admin owner : Address) (flag : Bool) (trap : Trap)
    (loaded : SacMetadata.administrator ctx.storage state.store = .ok admin.value)
    (denied : authorize state admin = .error trap) :
    setAuthorized ctx state owner flag = .error trap := by
  simp [setAuthorized, authorizeAdmin_denied ctx state admin trap loaded denied, Bind.bind, Except.bind]

theorem trust_contract (ctx : GuestLedger.Context) (state : GuestLedger.State) (owner : BitVec 256) :
    trust ctx state (.contract owner) = extend ctx state := by
  cases result : extend ctx state <;> simp [trust, result, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem transfer_result (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (args : List RuntimeVal) (check : Authorize) :
    invoke ctx state "transfer" args check =
      match args with
      | [sender, destination, raw] => do
        let sender ← address sender
        let (destination, mux) ← recipient destination
        let value ← amount raw
        return (.void, ← transfer ctx state sender destination mux value check)
      | _ => .error (.hostError 2 9) := by
  cases args with
  | nil => rfl
  | cons _ rest =>
    cases rest with
    | nil => rfl
    | cons _ rest =>
      cases rest with
      | nil => rfl
      | cons _ rest =>
        cases rest with
        | nil => rfl
        | cons _ rest =>
          cases rest with
          | nil => rfl
          | cons _ _ => rfl

theorem balance_result (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (args : List RuntimeVal) (check : Authorize) :
    invoke ctx state "balance" args check =
      match args with
      | [who] => do
        let who ← address who
        let live ← extend ctx state
        let (value, next) ← balance ctx live who
        return (intValue value, next)
      | _ => .error (.hostError 2 9) := by
  cases args with
  | nil => rfl
  | cons _ rest =>
    cases rest with
    | nil => rfl
    | cons _ rest =>
      cases rest with
      | nil => rfl
      | cons _ rest =>
        cases rest with
        | nil => rfl
        | cons _ rest =>
          cases rest with
          | nil => rfl
          | cons _ _ => rfl

/-- The SDK balance call can renew instance and balance TTLs. It leaves
every other contract-data slot as it was. -/
theorem balance_call_preserves_signed_authorization {ctx before after check value}
    (who : Address) (ran : invoke ctx before "balance" [who.value] check = .ok (value, after)) :
    after.signedAuthorization = before.signedAuthorization := by
  rw [balance_result] at ran
  obtain ⟨decoded, _, ran⟩ := successfulBind ran
  obtain ⟨live, extended, ran⟩ := successfulBind ran
  obtain ⟨⟨_, next⟩, read, done⟩ := successfulBind ran
  cases done
  have observed : after.signedAuthorization = live.signedAuthorization := by
    cases decoded with
    | account id =>
      simp only [balance, withAsset, Except.bind] at read
      split at read
      · contradiction
      · rename_i asset _
        cases executed : SacClassic.balance (classicContext ctx) asset live.classic id <;>
          simp [executed, Except.map] at read
        rw [← read.2]
    | contract id =>
      unfold balance at read
      cases executed : SacContractBalance.balance ctx.storage ctx.time live.store id with
      | error error => simp [executed, Except.map] at read
      | ok pair =>
        obtain ⟨_, _⟩ := pair
        simp [executed, Except.map] at read
        rw [← read.2]
  exact observed.trans (extended_signed_authorization extended)

theorem balance_call_preserves_other_slots {ctx before after check value}
    (who : Address)
    (success : invoke ctx before "balance" [who.value] check = .ok (value, after))
    (slot : Storage.Slot Auth.ContractId RuntimeVal)
    (outside : ∀ owner, slot ≠ ctx.storage.slot .persistent (SacContractBalance.key owner)) :
    after.store slot = before.store slot := by
  rw [balance_result] at success
  obtain ⟨decoded, decoding, success⟩ := successfulBind success
  have decodedExact : decoded = who := by
    cases who <;> simpa [Address.value, address] using decoding.symm
  subst decoded
  obtain ⟨live, extended, success⟩ := successfulBind success
  obtain ⟨⟨amount, next⟩, read, success⟩ := successfulBind success
  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at success
  obtain ⟨_, rfl⟩ := success
  rw [← extend_preserves_store extended]
  cases who with
  | account id =>
    simp only [balance, withAsset, Except.bind] at read
    split at read
    · contradiction
    · rename_i asset _
      cases ran : SacClassic.balance (classicContext ctx) asset live.classic id <;>
        simp_all [Except.map]
  | contract id =>
    unfold balance at read
    cases ran : SacContractBalance.balance ctx.storage ctx.time live.store id with
    | error error => simp [ran, Except.map] at read
    | ok output =>
      obtain ⟨quantity, store⟩ := output
      simp only [ran, Except.map, Except.ok.injEq, Prod.mk.injEq] at read
      obtain ⟨_, rfl⟩ := read
      unfold SacContractBalance.balance at ran
      obtain ⟨entry, _, ran⟩ := successfulBind ran
      cases entry with
      | none =>
        cases ran
        rfl
      | some raw =>
        obtain ⟨nextStore, renewed, ran⟩ := successfulBind ran
        obtain ⟨_, _, ran⟩ := successfulBind ran
        simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
        rw [← ran.2]
        unfold SacContractBalance.extend at renewed
        cases direct : Storage.extendContractDataTtl ctx.storage live.store ctx.time .persistent
              (SacContractBalance.key id) SacContractBalance.balanceThreshold SacContractBalance.balanceExtension with
        | error error => simp [direct, Except.mapError] at renewed
        | ok resulting =>
          simp [direct, Except.mapError] at renewed
          subst resulting
          exact Storage.extend_contract_data_ttl_other_slot _ _ _ _ _ _ _ _ direct _ (outside id)

theorem authorized_result (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (args : List RuntimeVal) (check : Authorize) :
    invoke ctx state "authorized" args check =
      match args with
      | [who] => do
        let who ← address who
        let live ← extend ctx state
        return (.bool (← authorized ctx live who), live)
      | _ => .error (.hostError 2 9) := by
  cases args with
  | nil => rfl
  | cons _ rest =>
    cases rest with
    | nil => rfl
    | cons _ rest =>
      cases rest with
      | nil => rfl
      | cons _ rest =>
        cases rest with
        | nil => rfl
        | cons _ rest =>
          cases rest with
          | nil => rfl
          | cons _ _ => rfl

theorem decimals_result (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (args : List RuntimeVal) (check : Authorize) :
    invoke ctx state "decimals" args check =
      match args with
      | [] => .ok (.u32 SacMetadata.decimals, state)
      | _ => .error (.hostError 2 9) := by
  cases args with
  | nil => rfl
  | cons _ rest =>
    cases rest with
    | nil => rfl
    | cons _ rest =>
      cases rest with
      | nil => rfl
      | cons _ rest =>
        cases rest with
        | nil => rfl
        | cons _ rest =>
          cases rest with
          | nil => rfl
          | cons _ _ => rfl

theorem name_result (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (args : List RuntimeVal) (check : Authorize) :
    invoke ctx state "name" args check =
      match args with
      | [] => (SacMetadata.metadata ctx.storage state.store).map fun text => (.string text.name, state)
      | _ => .error (.hostError 2 9) := by
  cases args with
  | nil => rfl
  | cons _ rest =>
    cases rest with
    | nil => rfl
    | cons _ rest =>
      cases rest with
      | nil => rfl
      | cons _ rest =>
        cases rest with
        | nil => rfl
        | cons _ rest =>
          cases rest with
          | nil => rfl
          | cons _ _ => rfl

theorem symbol_result (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (args : List RuntimeVal) (check : Authorize) :
    invoke ctx state "symbol" args check =
      match args with
      | [] => (SacMetadata.metadata ctx.storage state.store).map fun text => (.string text.symbol, state)
      | _ => .error (.hostError 2 9) := by
  cases args with
  | nil => rfl
  | cons _ rest =>
    cases rest with
    | nil => rfl
    | cons _ rest =>
      cases rest with
      | nil => rfl
      | cons _ rest =>
        cases rest with
        | nil => rfl
        | cons _ rest =>
          cases rest with
          | nil => rfl
          | cons _ _ => rfl

theorem admin_result (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (args : List RuntimeVal) (check : Authorize) :
    invoke ctx state "admin" args check =
      match args with
      | [] => (SacMetadata.administrator ctx.storage state.store).map (·, state)
      | _ => .error (.hostError 2 9) := by
  cases args with
  | nil => rfl
  | cons _ rest =>
    cases rest with
    | nil => rfl
    | cons _ rest =>
      cases rest with
      | nil => rfl
      | cons _ rest =>
        cases rest with
        | nil => rfl
        | cons _ rest =>
          cases rest with
          | nil => rfl
          | cons _ _ => rfl

theorem init_asset_result (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (args : List RuntimeVal) (check : Authorize) :
    invoke ctx state "init_asset" args check =
      match args with
      | [value] => do
        let .bytes bytes := value | throw (.hostError 8 8)
        return (.void, ← initAsset ctx state bytes)
      | _ => .error (.hostError 2 9) := by
  cases args with
  | nil => rfl
  | cons _ rest =>
    cases rest with
    | nil => rfl
    | cons _ rest =>
      cases rest with
      | nil => rfl
      | cons _ rest =>
        cases rest with
        | nil => rfl
        | cons _ rest =>
          cases rest with
          | nil => rfl
          | cons _ _ => rfl

theorem allowance_result (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (args : List RuntimeVal) (check : Authorize) :
    invoke ctx state "allowance" args check =
      match args with
      | [owner, spender] => do
        let (quantity, next) ← allowance ctx state (← address owner) (← address spender)
        return (intValue quantity, next)
      | _ => .error (.hostError 2 9) := by
  cases args with
  | nil => rfl
  | cons _ rest =>
    cases rest with
    | nil => rfl
    | cons _ rest =>
      cases rest with
      | nil => rfl
      | cons _ rest =>
        cases rest with
        | nil => rfl
        | cons _ rest =>
          cases rest with
          | nil => rfl
          | cons _ _ => rfl

theorem approve_result (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (args : List RuntimeVal) (check : Authorize) :
    invoke ctx state "approve" args check =
      match args with
      | [owner, spender, quantity, expiration] => do
        let owner ← address owner
        let spender ← address spender
        let value ← amount quantity
        let .u32 liveUntil := expiration | throw (.hostError 8 8)
        return (.void, ← approve ctx state owner spender value ⟨liveUntil⟩ check)
      | _ => .error (.hostError 2 9) := by
  cases args with
  | nil => rfl
  | cons _ rest =>
    cases rest with
    | nil => rfl
    | cons _ rest =>
      cases rest with
      | nil => rfl
      | cons _ rest =>
        cases rest with
        | nil => rfl
        | cons _ rest =>
          cases rest with
          | nil => rfl
          | cons _ _ => rfl

theorem transfer_from_result (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (args : List RuntimeVal) (check : Authorize) :
    invoke ctx state "transfer_from" args check =
      match args with
      | [spender, owner, destination, quantity] => do
        return (.void, ← transferFrom ctx state (← address spender) (← address owner)
          (← address destination) (← amount quantity) check)
      | _ => .error (.hostError 2 9) := by
  cases args with
  | nil => rfl
  | cons _ rest =>
    cases rest with
    | nil => rfl
    | cons _ rest =>
      cases rest with
      | nil => rfl
      | cons _ rest =>
        cases rest with
        | nil => rfl
        | cons _ rest =>
          cases rest with
          | nil => rfl
          | cons _ _ => rfl

theorem burn_result (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (args : List RuntimeVal) (check : Authorize) :
    invoke ctx state "burn" args check =
      match args with
      | [owner, quantity] => do
        return (.void, ← burn ctx state (← address owner) none (← amount quantity) check)
      | _ => .error (.hostError 2 9) := by
  cases args with
  | nil => rfl
  | cons _ rest =>
    cases rest with
    | nil => rfl
    | cons _ rest =>
      cases rest with
      | nil => rfl
      | cons _ rest =>
        cases rest with
        | nil => rfl
        | cons _ rest =>
          cases rest with
          | nil => rfl
          | cons _ _ => rfl

theorem burn_from_result (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (args : List RuntimeVal) (check : Authorize) :
    invoke ctx state "burn_from" args check =
      match args with
      | [spender, owner, quantity] => do
        let delegate ← address spender
        return (.void, ← burn ctx state (← address owner) (some delegate) (← amount quantity) check)
      | _ => .error (.hostError 2 9) := by
  cases args with
  | nil => rfl
  | cons _ rest =>
    cases rest with
    | nil => rfl
    | cons _ rest =>
      cases rest with
      | nil => rfl
      | cons _ rest =>
        cases rest with
        | nil => rfl
        | cons _ rest =>
          cases rest with
          | nil => rfl
          | cons _ _ => rfl

theorem mint_result (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (args : List RuntimeVal) (check : Authorize) :
    invoke ctx state "mint" args check =
      match args with
      | [destination, quantity] => do
        return (.void, ← mint ctx state (← address destination) (← amount quantity) check)
      | _ => .error (.hostError 2 9) := by
  cases args with
  | nil => rfl
  | cons _ rest =>
    cases rest with
    | nil => rfl
    | cons _ rest =>
      cases rest with
      | nil => rfl
      | cons _ rest =>
        cases rest with
        | nil => rfl
        | cons _ rest =>
          cases rest with
          | nil => rfl
          | cons _ _ => rfl

theorem clawback_result (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (args : List RuntimeVal) (check : Authorize) :
    invoke ctx state "clawback" args check =
      match args with
      | [owner, quantity] => do
        return (.void, ← clawback ctx state (← address owner) (← amount quantity) check)
      | _ => .error (.hostError 2 9) := by
  cases args with
  | nil => rfl
  | cons _ rest =>
    cases rest with
    | nil => rfl
    | cons _ rest =>
      cases rest with
      | nil => rfl
      | cons _ rest =>
        cases rest with
        | nil => rfl
        | cons _ rest =>
          cases rest with
          | nil => rfl
          | cons _ _ => rfl

theorem set_admin_result (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (args : List RuntimeVal) (check : Authorize) :
    invoke ctx state "set_admin" args check =
      match args with
      | [successor] => do
        return (.void, ← setAdmin ctx state (← address successor) check)
      | _ => .error (.hostError 2 9) := by
  cases args with
  | nil => rfl
  | cons _ rest =>
    cases rest with
    | nil => rfl
    | cons _ rest =>
      cases rest with
      | nil => rfl
      | cons _ rest =>
        cases rest with
        | nil => rfl
        | cons _ rest =>
          cases rest with
          | nil => rfl
          | cons _ _ => rfl

theorem set_authorized_result (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (args : List RuntimeVal) (check : Authorize) :
    invoke ctx state "set_authorized" args check =
      match args with
      | [owner, flag] => do
        let owner ← address owner
        let .bool flag := flag | throw (.hostError 8 8)
        return (.void, ← setAuthorized ctx state owner flag check)
      | _ => .error (.hostError 2 9) := by
  cases args with
  | nil => rfl
  | cons _ rest =>
    cases rest with
    | nil => rfl
    | cons _ rest =>
      cases rest with
      | nil => rfl
      | cons _ rest =>
        cases rest with
        | nil => rfl
        | cons _ rest =>
          cases rest with
          | nil => rfl
          | cons _ _ => rfl

theorem trust_result (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (args : List RuntimeVal) (check : Authorize) :
    invoke ctx state "trust" args check =
      match args with
      | [owner] => do
        return (.void, ← trust ctx state (← address owner) check)
      | _ => .error (.hostError 2 9) := by
  cases args with
  | nil => rfl
  | cons _ rest =>
    cases rest with
    | nil => rfl
    | cons _ rest =>
      cases rest with
      | nil => rfl
      | cons _ rest =>
        cases rest with
        | nil => rfl
        | cons _ rest =>
          cases rest with
          | nil => rfl
          | cons _ _ => rfl

end SorobanLean.Host.StellarAsset
