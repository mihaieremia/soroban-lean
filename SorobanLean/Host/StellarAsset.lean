import SorobanLean.Host.SacAllowance
import SorobanLean.Host.SacContractBalance
import SorobanLean.Host.SacMetadata

namespace SorobanLean.Host.StellarAsset

open SacMetadata (symbolValue)
open SacContractBalance (successfulBind)

inductive Address where
  | account (id : BitVec 256)
  | contract (id : BitVec 256)
  deriving DecidableEq

def Address.value : Address → RuntimeVal
  | .account id => .address id
  | .contract id => .contractAddress id

def address : RuntimeVal → Except HostError Address
  | .address id => .ok (.account id)
  | .contractAddress id => .ok (.contract id)
  | _ => .error (.hostError 8 8)

def recipient : RuntimeVal → Except HostError (Address × Option (BitVec 64))
  | .muxedAccount id mux => .ok (.account id, some mux)
  | .muxedContract id mux => .ok (.contract id, some mux)
  | value => (address value).map (·, none)

def intValue (value : Int) : RuntimeVal := .int128 .signed (BitVec.ofInt 128 value)

def amount : RuntimeVal → Except HostError Int := SacContractBalance.decodeSigned128

def classicContext (ctx : LedgerState.Context) : SacClassic.Context :=
  ctx.classic.getD { sequence := ctx.time.sequence }

def extend (ctx : LedgerState.Context) (state : LedgerState.State) :
    Except HostError LedgerState.State := do
  let refs := LedgerState.effectiveReferences state.store state.contractTtl
  let lifecycle ← (ContractTtl.extendBoth ctx.ttlContext refs ctx.time ctx.contractId
    (6 * 17280) (7 * 17280)).mapError HostError.ofContractTtlError
  return { state with contractTtl := lifecycle }

def Address.toStrKey : Address → StrKey.Address
  | .account id => .account id
  | .contract id => .contract id

abbrev Authorize := LedgerState.State → Address → Except HostError LedgerState.State

def authorize (state : LedgerState.State) (sender : Address)
    (ctx : Option LedgerState.Context := none) : Except HostError LedgerState.State :=
  LedgerState.authorizeAddressOpt ctx state sender.toStrKey .current

private def withAsset (ctx : LedgerState.Context) (state : LedgerState.State)
    (run : ContractId.Asset → Except HostError α) : Except HostError α :=
  (SacMetadata.asset ctx.storage state.store).bind run

private def policy (check : SacClassic.Context → ContractId.Asset → SacClassic.State → Except HostError Bool)
    (ctx : LedgerState.Context) (state : LedgerState.State) : Unit → Except HostError Bool :=
  fun _ => withAsset ctx state fun asset => check (classicContext ctx) asset state.classic

def rawBalance (ctx : LedgerState.Context) (state : LedgerState.State) :
    Address → Except HostError (Int × LedgerState.State)
  | .account id => withAsset ctx state fun asset =>
    (SacClassic.balance (classicContext ctx) asset state.classic id).map (·, state)
  | .contract id => (SacContractBalance.balance ctx.storage ctx.time state.store id).map
    fun (value, store) => (value, { state with store })

def rawAuthorized (ctx : LedgerState.Context) (state : LedgerState.State) : Address → Except HostError Bool
  | .account id => withAsset ctx state fun asset =>
    SacClassic.authorized (classicContext ctx) asset state.classic id
  | .contract id =>
    SacContractBalance.authorized ctx.storage state.store id (policy SacClassic.authRequired ctx state)

def balance (ctx : LedgerState.Context) (state : LedgerState.State) (who : Address) :
    Except HostError (Int × LedgerState.State) := do
  let live ← extend ctx state
  rawBalance ctx live who

def authorized (ctx : LedgerState.Context) (state : LedgerState.State) (who : Address) :
    Except HostError (Bool × LedgerState.State) := do
  let live ← extend ctx state
  return (← rawAuthorized ctx live who, live)

private def updateClassic (ctx : LedgerState.Context) (state : LedgerState.State)
    (asset : ContractId.Asset) (id : BitVec 256) (quantity delta : Int) :
    Except HostError LedgerState.State := do
  if quantity > SacClassic.maxI64 then throw SacClassic.amountOverflow
  let classic ← SacClassic.applyDelta (classicContext ctx) asset state.classic id delta
  return { state with classic }

private def applyClassic (ctx : LedgerState.Context) (state : LedgerState.State) (id : BitVec 256)
    (quantity delta : Int) : Except HostError LedgerState.State :=
  withAsset ctx state fun asset => do
    unless ← SacClassic.authorized (classicContext ctx) asset state.classic id do
      throw (.hostError 0 11)
    updateClassic ctx state asset id quantity delta

def spend (ctx : LedgerState.Context) (state : LedgerState.State) (sender : Address) (quantity : Int) :
    Except HostError LedgerState.State :=
  match sender with
  | .account id => applyClassic ctx state id quantity (-quantity)
  | .contract id =>
    (SacContractBalance.spend ctx.storage ctx.time state.store id quantity
      (policy SacClassic.authRequired ctx state)).map fun store => { state with store }

def receive (ctx : LedgerState.Context) (state : LedgerState.State) (destination : Address) (quantity : Int) :
    Except HostError LedgerState.State :=
  match destination with
  | .account id => applyClassic ctx state id quantity quantity
  | .contract id =>
    (SacContractBalance.receive ctx.storage ctx.time state.store id quantity
      (policy SacClassic.authRequired ctx state) (policy SacClassic.clawbackEnabled ctx state)).map
      fun store => { state with store }

private def spendIgnoringAuthorization (ctx : LedgerState.Context) (state : LedgerState.State)
    (sender : Address) (quantity : Int) : Except HostError LedgerState.State :=
  match sender with
  | .account id => withAsset ctx state fun asset => updateClassic ctx state asset id quantity (-quantity)
  | .contract id => (SacContractBalance.spendWithoutAuthorization ctx.storage ctx.time state.store
      id quantity).map fun store => { state with store }

private def isIssuer (ctx : LedgerState.Context) (state : LedgerState.State) (who : Address) :
    Except HostError Bool :=
  withAsset ctx state fun asset =>
    pure (match who with | .account id => SacClassic.isIssuer asset id | .contract _ => false)

def amountData (quantity : Int) : Option (BitVec 64) → RuntimeVal
  | none => intValue quantity
  | some id => .map [(symbolValue "amount", intValue quantity), (symbolValue "to_muxed_id", .u64 id)]

private def event (ctx : LedgerState.Context) (state : LedgerState.State)
    (topics : List RuntimeVal) (payload : RuntimeVal) : Except HostError Events.Buffer := do
  let metadata ← SacMetadata.metadata ctx.storage state.store
  return Events.record state.events ctx.contractId (topics ++ [.string metadata.name]) payload

private def emit (ctx : LedgerState.Context) (state : LedgerState.State) (tag : String)
    (addresses : List RuntimeVal) (payload : RuntimeVal) : Except HostError LedgerState.State := do
  let events ← event ctx state (symbolValue tag :: addresses) payload
  return { state with events }

def transferEvent (ctx : LedgerState.Context) (state : LedgerState.State)
    (sender destination : Address) (mux : Option (BitVec 64)) (quantity : Int) : Except HostError Events.Buffer := do
  let data := amountData quantity mux
  let transfer := ([symbolValue "transfer", sender.value, destination.value], data)
  let (topics, payload) ←
    if sender = destination then pure transfer
    else if ← isIssuer ctx state sender then pure ([symbolValue "mint", destination.value], data)
    else if ← isIssuer ctx state destination then pure ([symbolValue "burn", sender.value], intValue quantity)
    else pure transfer
  event ctx state topics payload

private def moveBalances (ctx : LedgerState.Context) (state : LedgerState.State)
    (sender destination : Address) (mux : Option (BitVec 64)) (quantity : Int) :
    Except HostError LedgerState.State := do
  let spent ← spend ctx state sender quantity
  let received ← receive ctx spent destination quantity
  let events ← transferEvent ctx received sender destination mux quantity
  return { received with events }

def transfer (ctx : LedgerState.Context) (state : LedgerState.State) (sender destination : Address)
    (mux : Option (BitVec 64)) (quantity : Int) (check : Authorize := fun s a => authorize s a (some ctx)) :
    Except HostError LedgerState.State := do
  if quantity < 0 then throw (.hostError 0 8)
  let checked ← check state sender
  let live ← extend ctx checked
  moveBalances ctx live sender destination mux quantity

def allowance (ctx : LedgerState.Context) (state : LedgerState.State) (owner spender : Address) :
    Except HostError (Int × LedgerState.State) := do
  let live ← extend ctx state
  let quantity ← SacAllowance.read ctx.storage ctx.time live.store owner.value spender.value
  return (quantity, live)

def approve (ctx : LedgerState.Context) (state : LedgerState.State) (owner spender : Address)
    (quantity : Int) (liveUntil : UInt32) (check : Authorize := fun s a => authorize s a (some ctx)) :
    Except HostError LedgerState.State := do
  if quantity < 0 then throw (.hostError 0 8)
  let checked ← check state owner
  let live ← extend ctx checked
  let store ← SacAllowance.write ctx.storage ctx.time live.store owner.value spender.value quantity liveUntil
  emit ctx { live with store } "approve" [owner.value, spender.value]
    (.vector [intValue quantity, .u32 liveUntil.toBitVec])

private def deductAllowance (ctx : LedgerState.Context) (state : LedgerState.State)
    (owner spender : Address) (quantity : Int) : Except HostError LedgerState.State := do
  let store ← SacAllowance.spend ctx.storage ctx.time state.store owner.value spender.value quantity
  return { state with store }

def transferFrom (ctx : LedgerState.Context) (state : LedgerState.State)
    (spender owner destination : Address) (quantity : Int) (check : Authorize := fun s a => authorize s a (some ctx)) :
    Except HostError LedgerState.State := do
  if quantity < 0 then throw (.hostError 0 8)
  let checked ← check state spender
  let live ← extend ctx checked
  let delegated ← deductAllowance ctx live owner spender quantity
  moveBalances ctx delegated owner destination none quantity

private def rejectIssuer (ctx : LedgerState.Context) (state : LedgerState.State)
    (who : Address) : Except HostError Unit := do
  if ← isIssuer ctx state who then throw (.hostError 0 2)

/-- Burn directly or spend an allowance first, according to the entry point. -/
def burn (ctx : LedgerState.Context) (state : LedgerState.State) (owner : Address)
    (spender : Option Address) (quantity : Int) (check : Authorize := fun s a => authorize s a (some ctx)) :
    Except HostError LedgerState.State := do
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

private def authorizeAdmin (ctx : LedgerState.Context) (state : LedgerState.State)
    (check : Authorize := fun s a => authorize s a (some ctx)) :
    Except HostError (Address × LedgerState.State) := do
  let admin ← address (← SacMetadata.administrator ctx.storage state.store)
  return (admin, ← check state admin)

def mint (ctx : LedgerState.Context) (state : LedgerState.State)
    (destination : Address) (quantity : Int) (check : Authorize := fun s a => authorize s a (some ctx)) :
    Except HostError LedgerState.State := do
  if quantity < 0 then throw (.hostError 0 8)
  rejectIssuer ctx state destination
  let (_, checked) ← authorizeAdmin ctx state check
  let live ← extend ctx checked
  let credited ← receive ctx live destination quantity
  emit ctx credited "mint" [destination.value] (intValue quantity)

private def checkClawbackable (ctx : LedgerState.Context) (state : LedgerState.State) :
    Address → Except HostError Unit
  | .account id => withAsset ctx state fun asset =>
    SacClassic.checkClawbackable (classicContext ctx) asset state.classic id
  | .contract id => SacContractBalance.checkClawbackable ctx.storage state.store id

def clawback (ctx : LedgerState.Context) (state : LedgerState.State)
    (owner : Address) (quantity : Int) (check : Authorize := fun s a => authorize s a (some ctx)) :
    Except HostError LedgerState.State := do
  if quantity < 0 then throw (.hostError 0 8)
  checkClawbackable ctx state owner
  rejectIssuer ctx state owner
  let (_, checked) ← authorizeAdmin ctx state check
  let live ← extend ctx checked
  let debited ← spendIgnoringAuthorization ctx live owner quantity
  emit ctx debited "clawback" [owner.value] (intValue quantity)

def setAdmin (ctx : LedgerState.Context) (state : LedgerState.State)
    (successor : Address) (check : Authorize := fun s a => authorize s a (some ctx)) : Except HostError LedgerState.State := do
  let (admin, checked) ← authorizeAdmin ctx state check
  let live ← extend ctx checked
  let store ← (Storage.putContractData ctx.storage live.store .instance SacMetadata.adminKey
    successor.value).mapError HostError.ofStorageError
  emit ctx { live with store } "set_admin" [admin.value] successor.value

def setAuthorized (ctx : LedgerState.Context) (state : LedgerState.State)
    (owner : Address) (flag : Bool) (check : Authorize := fun s a => authorize s a (some ctx)) : Except HostError LedgerState.State := do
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

def trust (ctx : LedgerState.Context) (state : LedgerState.State)
    (owner : Address) (check : Authorize := fun s a => authorize s a (some ctx)) : Except HostError LedgerState.State := do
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

def initAsset (ctx : LedgerState.Context) (state : LedgerState.State) (bytes : ByteArray) :
    Except HostError LedgerState.State := do
  let initialized ← (Storage.hasContractData ctx.storage state.store .instance SacMetadata.assetKey)
    |>.mapError HostError.ofStorageError
  if initialized then throw (.hostError 0 3)
  let asset ← (ContractId.decodeAsset bytes).mapError HostError.ofXdrError
  unless validAsset asset do throw (.hostError 8 2)
  let some ledger := ctx.ledgerInfo | throw (.hostError 2 7)
  unless ctx.contractId = ContractId.derive ledger.networkId (.fromAsset asset) do throw (.hostError 2 7)
  let mut store := state.store
  for (key, value) in SacMetadata.initialData asset do
    store ← (Storage.putContractData ctx.storage store .instance key value)
      |>.mapError HostError.ofStorageError
  return { state with store }

def invoke (ctx : LedgerState.Context) (state : LedgerState.State) (name : String)
    (args : List RuntimeVal) (check : Authorize := fun s a => authorize s a (some ctx)) :
    Except HostError (RuntimeVal × LedgerState.State) :=
  let badArity : Except HostError (RuntimeVal × LedgerState.State) := .error (.hostError 2 9)
  match name, args with
  | "transfer", [sender, destination, raw] => do
    let (dst, mux) ← recipient destination
    return (.void, ← transfer ctx state (← address sender) dst mux (← amount raw) check)
  | "balance", [who] => do let (v, next) ← balance ctx state (← address who); return (intValue v, next)
  | "authorized", [who] => do let (f, next) ← authorized ctx state (← address who); return (.bool f, next)
  | "decimals", [] => .ok (.u32 SacMetadata.decimals, state)
  | "name", [] => (SacMetadata.metadata ctx.storage state.store).map fun text => (.string text.name, state)
  | "symbol", [] => (SacMetadata.metadata ctx.storage state.store).map fun text => (.string text.symbol, state)
  | "admin", [] => (SacMetadata.administrator ctx.storage state.store).map (·, state)
  | "init_asset", [value] => do
    let .bytes bytes := value | throw (.hostError 8 8)
    return (.void, ← initAsset ctx state bytes)
  | "allowance", [owner, spender] => do
    let (q, next) ← allowance ctx state (← address owner) (← address spender); return (intValue q, next)
  | "approve", [owner, spender, quantity, expiration] => do
    let owner ← address owner; let spender ← address spender; let value ← amount quantity
    let .u32 liveUntil := expiration | throw (.hostError 8 8)
    return (.void, ← approve ctx state owner spender value ⟨liveUntil⟩ check)
  | "transfer_from", [spender, owner, destination, quantity] => do
    return (.void, ← transferFrom ctx state (← address spender) (← address owner)
      (← address destination) (← amount quantity) check)
  | "burn", [owner, quantity] => do
    return (.void, ← burn ctx state (← address owner) none (← amount quantity) check)
  | "burn_from", [spender, owner, quantity] => do
    return (.void, ← burn ctx state (← address owner) (some (← address spender)) (← amount quantity) check)
  | "mint", [destination, quantity] => do
    return (.void, ← mint ctx state (← address destination) (← amount quantity) check)
  | "clawback", [owner, quantity] => do
    return (.void, ← clawback ctx state (← address owner) (← amount quantity) check)
  | "set_admin", [successor] => do return (.void, ← setAdmin ctx state (← address successor) check)
  | "set_authorized", [owner, flag] => do
    let owner ← address owner
    let .bool b := flag | throw (.hostError 8 8)
    return (.void, ← setAuthorized ctx state owner b check)
  | "trust", [owner] => do return (.void, ← trust ctx state (← address owner) check)
  | "transfer", _ | "balance", _ | "authorized", _ | "decimals", _ | "name", _ | "symbol", _
  | "admin", _ | "init_asset", _ | "allowance", _ | "approve", _ | "transfer_from", _ | "burn", _
  | "burn_from", _ | "mint", _ | "clawback", _ | "set_admin", _ | "set_authorized", _ | "trust", _ => badArity
  | _, _ => .error (.hostError 8 2)

theorem transfer_negative (ctx : LedgerState.Context) (state : LedgerState.State)
    (sender destination : Address) (mux : Option (BitVec 64)) (quantity : Int) (negative : quantity < 0) :
    transfer ctx state sender destination mux quantity = .error (.hostError 0 8) := by
  simp [transfer, negative, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

theorem transfer_effect (ctx : LedgerState.Context) (state checked live spent received : LedgerState.State)
    (sender destination : Address) (mux : Option (BitVec 64)) (quantity : Int) (events : Events.Buffer)
    (nonnegative : 0 ≤ quantity) (authentication : authorize state sender (some ctx) = .ok checked)
    (ttl : extend ctx checked = .ok live) (debit : spend ctx live sender quantity = .ok spent)
    (credit : receive ctx spent destination quantity = .ok received)
    (emitted : transferEvent ctx received sender destination mux quantity = .ok events) :
    transfer ctx state sender destination mux quantity = .ok { received with events } := by
  simp [transfer, moveBalances, Int.not_lt.mpr nonnegative, authentication, ttl, debit, credit, emitted,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem transfer_ok_elim {ctx before after sender destination mux quantity check}
    (ran : transfer ctx before sender destination mux quantity check = .ok after) :
    0 ≤ quantity ∧ ∃ checked live spent received events,
      check before sender = .ok checked ∧ extend ctx checked = .ok live ∧
      spend ctx live sender quantity = .ok spent ∧ receive ctx spent destination quantity = .ok received ∧
      transferEvent ctx received sender destination mux quantity = .ok events ∧
      after = { received with events } := by
  unfold transfer at ran; split at ran <;> try contradiction
  rename_i hNeg
  obtain ⟨checked, hAuth, ran⟩ := successfulBind ran
  obtain ⟨live, hExt, ran⟩ := successfulBind ran
  unfold moveBalances at ran
  obtain ⟨spent, hSpend, ran⟩ := successfulBind ran
  obtain ⟨received, hReceive, ran⟩ := successfulBind ran
  obtain ⟨events, hEv, hDone⟩ := successfulBind ran
  cases hDone
  exact ⟨Int.not_lt.mp hNeg, checked, live, spent, received, events, hAuth, hExt, hSpend, hReceive, hEv, rfl⟩

theorem transferFrom_ok_elim {ctx before after spender owner destination quantity check}
    (ran : transferFrom ctx before spender owner destination quantity check = .ok after) :
    0 ≤ quantity ∧ ∃ checked live allowStore spent received events,
      check before spender = .ok checked ∧ extend ctx checked = .ok live ∧
      SacAllowance.spend ctx.storage ctx.time live.store owner.value spender.value quantity = .ok allowStore ∧
      spend ctx { live with store := allowStore } owner quantity = .ok spent ∧
      receive ctx spent destination quantity = .ok received ∧
      transferEvent ctx received owner destination none quantity = .ok events ∧
      after = { received with events } := by
  unfold transferFrom at ran; split at ran <;> try contradiction
  rename_i hNeg
  obtain ⟨checked, hAuth, ran⟩ := successfulBind ran
  obtain ⟨live, hExt, ran⟩ := successfulBind ran
  obtain ⟨delegated, hDed, ran⟩ := successfulBind ran
  obtain ⟨allowStore, hAllow, hDelEq⟩ := successfulBind hDed; cases hDelEq
  unfold moveBalances at ran
  obtain ⟨spent, hSpend, ran⟩ := successfulBind ran
  obtain ⟨received, hReceive, ran⟩ := successfulBind ran
  obtain ⟨events, hEv, hDone⟩ := successfulBind ran
  cases hDone
  exact ⟨Int.not_lt.mp hNeg, checked, live, allowStore, spent, received, events,
    hAuth, hExt, hAllow, hSpend, hReceive, hEv, rfl⟩

private theorem applyClassic_elim {ctx before after id quantity delta}
    (h : applyClassic ctx before id quantity delta = .ok after) :
    ∃ asset, SacMetadata.asset ctx.storage before.store = .ok asset ∧
      ∃ classic, SacClassic.applyDelta (classicContext ctx) asset before.classic id delta = .ok classic ∧
        after = { before with classic } := by
  obtain ⟨asset, hAsset, h⟩ := successfulBind h
  obtain ⟨_ | _, _, h⟩ := successfulBind h <;> try contradiction
  unfold updateClassic at h; split at h <;> try contradiction
  obtain ⟨classic, hD, hPure⟩ := successfulBind h; cases hPure
  exact ⟨asset, hAsset, classic, hD, rfl⟩

private theorem apply_classic_preserves_fields {ctx before after id quantity delta}
    (success : applyClassic ctx before id quantity delta = .ok after) :
    after.store = before.store ∧ after.signedAuthorization = before.signedAuthorization := by
  obtain ⟨_, _, _, _, rfl⟩ := applyClassic_elim success; exact ⟨rfl, rfl⟩

private theorem apply_classic_preserves_store {ctx before after id quantity delta}
    (success : applyClassic ctx before id quantity delta = .ok after) : after.store = before.store :=
  (apply_classic_preserves_fields success).1

theorem extend_preserves_fields {ctx before after}
    (ran : extend ctx before = .ok after) :
    after.store = before.store ∧ after.signedAuthorization = before.signedAuthorization ∧
      after.classic = before.classic := by
  unfold extend at ran; obtain ⟨_, _, done⟩ := successfulBind ran; cases done; exact ⟨rfl, rfl, rfl⟩

private theorem mapped_store_preserves_signed_authorization {state after : LedgerState.State}
    {changeStore : Except HostError LedgerState.Store}
    (ran : changeStore.map (fun store => { state with store }) = .ok after) :
    after.signedAuthorization = state.signedAuthorization := by
  cases changeStore <;> cases ran; rfl

/-- Only the authorization callback can change signed authorization
during a successful transfer. Balance, TTL and event updates preserve it. -/
theorem transfer_signed_authorization {ctx before after sender destination mux quantity check}
    (ran : transfer ctx before sender destination mux quantity check = .ok after) :
    ∃ checked, check before sender = .ok checked ∧ after.signedAuthorization = checked.signedAuthorization := by
  obtain ⟨_, checked, live, spent, received, _, authorized, extended, debit, credit, _, rfl⟩ :=
    transfer_ok_elim ran
  have debitFrame : spent.signedAuthorization = live.signedAuthorization := by
    cases sender <;> first
      | exact (apply_classic_preserves_fields debit).2
      | exact mapped_store_preserves_signed_authorization debit
  have creditFrame : received.signedAuthorization = spent.signedAuthorization := by
    cases destination <;> first
      | exact (apply_classic_preserves_fields credit).2
      | exact mapped_store_preserves_signed_authorization credit
  exact ⟨checked, authorized, creditFrame.trans (debitFrame.trans (extend_preserves_fields extended).2.1)⟩

theorem authorize_preserves_store {before after sender}
    (ctx : Option LedgerState.Context := none)
    (noSigned : before.signedAuthorization = none)
    (success : authorize before sender ctx = .ok after) : after.store = before.store :=
  LedgerState.authorizeAddressOpt_source_preserves_store noSigned success

theorem authorize_preserves_non_nonce_slots {before after sender}
    {ctx : Option LedgerState.Context}
    (success : authorize before sender ctx = .ok after)
    (slot : Storage.Slot Auth.ContractId RuntimeVal)
    (nonNonce : ∀ key, slot ≠ LedgerState.nonceSlot key) :
    after.store slot = before.store slot :=
  LedgerState.authorizeAddressOpt_preserves_non_nonce_slots success slot nonNonce

/-- A successful transfer changes only SAC balance slots and any effects
of the supplied authentication callback. -/
theorem transfer_preserves_other_slots_of_authorize {ctx before after sender destination mux quantity check}
    (success : transfer ctx before sender destination mux quantity check = .ok after)
    (slot : Storage.Slot Auth.ContractId RuntimeVal)
    (outside : ∀ owner, slot ≠ ctx.storage.slot .persistent (SacContractBalance.key owner))
    (authFrame : ∀ checked, check before sender = .ok checked → checked.store slot = before.store slot) :
    after.store slot = before.store slot := by
  obtain ⟨_, checked, live, spent, received, _, authorized, extended, debit, credit, _, rfl⟩ :=
    transfer_ok_elim success
  have debitFrame : spent.store slot = live.store slot := by
    cases sender with
    | account id => rw [apply_classic_preserves_store debit]
    | contract id =>
      obtain ⟨store, executed, rfl⟩ := SacContractBalance.map_eq_ok debit
      exact SacContractBalance.spend_preserves_other_slot _ _ _ _ _ _ _ executed slot (outside id)
  have creditFrame : received.store slot = spent.store slot := by
    cases destination with
    | account id => rw [apply_classic_preserves_store credit]
    | contract id =>
      obtain ⟨store, executed, rfl⟩ := SacContractBalance.map_eq_ok credit
      exact SacContractBalance.receive_preserves_other_slot _ _ _ _ _ _ _ _ executed slot (outside id)
  exact creditFrame.trans (debitFrame.trans (by rw [(extend_preserves_fields extended).1, authFrame checked authorized]))

theorem transfer_preserves_other_slots {ctx before after sender destination mux quantity}
    (noSigned : before.signedAuthorization = none)
    (success : transfer ctx before sender destination mux quantity = .ok after)
    (slot : Storage.Slot Auth.ContractId RuntimeVal)
    (outside : ∀ owner, slot ≠ ctx.storage.slot .persistent (SacContractBalance.key owner)) :
    after.store slot = before.store slot :=
  transfer_preserves_other_slots_of_authorize success slot outside fun _ checked => by
    rw [authorize_preserves_store (some ctx) noSigned checked]

theorem transfer_preserves_non_nonce_slots {ctx before after sender destination mux quantity}
    (success : transfer ctx before sender destination mux quantity = .ok after)
    (slot : Storage.Slot Auth.ContractId RuntimeVal)
    (outside : ∀ owner, slot ≠ ctx.storage.slot .persistent (SacContractBalance.key owner))
    (nonNonce : ∀ key, slot ≠ LedgerState.nonceSlot key) :
    after.store slot = before.store slot :=
  transfer_preserves_other_slots_of_authorize success slot outside fun _ checked =>
    authorize_preserves_non_nonce_slots checked slot nonNonce

theorem transfer_preserves_persistent_other_slots {ctx before after sender destination mux quantity}
    (success : transfer ctx before sender destination mux quantity = .ok after)
    (slot : Storage.Slot Auth.ContractId RuntimeVal)
    (nonTemp : slot.durability ≠ .temporary)
    (outside : ∀ owner, slot ≠ ctx.storage.slot .persistent (SacContractBalance.key owner)) :
    after.store slot = before.store slot :=
  transfer_preserves_non_nonce_slots success slot outside fun key hEq =>
    nonTemp (hEq ▸ LedgerState.nonceSlot_durability key)

theorem spend_native_existing (ctx : LedgerState.Context) (state : LedgerState.State)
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

theorem invoke_balance (ctx : LedgerState.Context) (state live next : LedgerState.State)
    (who : Address) (value : Int) (extension : extend ctx state = .ok live)
    (read : rawBalance ctx live who = .ok (value, next)) :
    invoke ctx state "balance" [who.value] = .ok (intValue value, next) := by
  cases who <;> simp [invoke, balance, Address.value, address, extension, read, Bind.bind, Except.bind,
    Pure.pure, Except.pure]

theorem invoke_authorized (ctx : LedgerState.Context) (state live : LedgerState.State)
    (who : Address) (value : Bool) (extension : extend ctx state = .ok live)
    (allowed : rawAuthorized ctx live who = .ok value) :
    invoke ctx state "authorized" [who.value] = .ok (.bool value, live) := by
  cases who <;> simp [invoke, authorized, Address.value, address, extension, allowed, Bind.bind,
    Except.bind, Pure.pure, Except.pure]

theorem invoke_balance_eq_balance (ctx : LedgerState.Context) (state : LedgerState.State)
    (who : Address) (check : Authorize := fun s a => authorize s a (some ctx)) :
    invoke ctx state "balance" [who.value] check =
      (balance ctx state who).map fun (value, next) => (intValue value, next) := by
  cases who <;> simp [invoke, Address.value, address, Bind.bind, Except.bind, Pure.pure,
    Except.pure, Except.map] <;> cases balance ctx state _ <;> rfl

theorem invoke_authorized_eq_authorized (ctx : LedgerState.Context) (state : LedgerState.State)
    (who : Address) (check : Authorize := fun s a => authorize s a (some ctx)) :
    invoke ctx state "authorized" [who.value] check =
      (authorized ctx state who).map fun (flag, next) => (.bool flag, next) := by
  cases who <;> simp [invoke, Address.value, address, Bind.bind, Except.bind, Pure.pure,
    Except.pure, Except.map] <;> cases authorized ctx state _ <;> rfl

theorem rawBalance_preserves_fields {ctx live next who value}
    (h : rawBalance ctx live who = .ok (value, next)) :
    next.contractTtl = live.contractTtl ∧ next.signedAuthorization = live.signedAuthorization ∧
      (∀ id, who = .account id → next.store = live.store) := by
  cases who with
  | account _ =>
    obtain ⟨_, _, done⟩ := successfulBind h
    obtain ⟨_, _, hEq⟩ := SacContractBalance.map_eq_ok done; cases hEq; exact ⟨rfl, rfl, fun _ _ => rfl⟩
  | contract _ =>
    obtain ⟨⟨_, _⟩, _, hEq⟩ := SacContractBalance.map_eq_ok h; cases hEq; exact ⟨rfl, rfl, fun _ hc => by cases hc⟩

theorem rawBalance_preserves_other_slots {ctx live next who value}
    (raw : rawBalance ctx live who = .ok (value, next))
    (slot : Storage.Slot Auth.ContractId RuntimeVal)
    (outside : ∀ owner, slot ≠ ctx.storage.slot .persistent (SacContractBalance.key owner)) :
    next.store slot = live.store slot := by
  cases who with
  | account id => rw [(rawBalance_preserves_fields raw).2.2 id rfl]
  | contract id =>
    obtain ⟨⟨_, _⟩, hBal, hMap⟩ := SacContractBalance.map_eq_ok raw; cases hMap
    obtain ⟨_ | _, _, hBal⟩ := successfulBind hBal
    · cases hBal; rfl
    · obtain ⟨_, renewed, hBal⟩ := successfulBind hBal
      obtain ⟨_, _, hBal⟩ := successfulBind hBal; cases hBal
      exact Storage.extend_contract_data_ttl_other_slot _ _ _ _ _ _ _ _
        (SacContractBalance.mapError_eq_ok renewed) _ (outside id)

/-- `rawBalance` renews at most one TTL and changes no stored value. -/
theorem rawBalance_preserves_valueAt {ctx live next who value}
    (raw : rawBalance ctx live who = .ok (value, next)) (slot : Storage.Slot Auth.ContractId RuntimeVal) :
    Storage.valueAt next.store slot = Storage.valueAt live.store slot := by
  cases who with
  | account id => rw [(rawBalance_preserves_fields raw).2.2 id rfl]
  | contract id =>
    obtain ⟨⟨_, _⟩, hBal, hMap⟩ := SacContractBalance.map_eq_ok raw; cases hMap
    obtain ⟨_ | _, _, hBal⟩ := successfulBind hBal
    · cases hBal; rfl
    · obtain ⟨ext, renewed, hBal⟩ := successfulBind hBal
      obtain ⟨_, _, hBal⟩ := successfulBind hBal; cases hBal
      by_cases hSlot : slot = ctx.storage.slot .persistent (SacContractBalance.key id)
      · subst hSlot
        exact (SacContractBalance.extend_effect _ _ _ _ _ renewed).1
      · simp only [Storage.valueAt, Storage.extend_contract_data_ttl_other_slot _ _ _ _ _ _ _ _
          (SacContractBalance.mapError_eq_ok renewed) _ hSlot]

theorem balance_extends_ttl {ctx : LedgerState.Context} {state next : LedgerState.State}
    {who : Address} {value : Int} (ok : balance ctx state who = .ok (value, next)) :
    ∃ live, extend ctx state = .ok live ∧ rawBalance ctx live who = .ok (value, next) ∧
      next.contractTtl = live.contractTtl := by
  obtain ⟨live, extended, read⟩ := successfulBind ok
  exact ⟨live, extended, read, (rawBalance_preserves_fields read).1⟩

/-- The SAC `balance` call renews TTLs only: every stored value is unchanged. -/
theorem balance_preserves_valueAt {ctx : LedgerState.Context} {state next : LedgerState.State}
    {who : Address} {value : Int} (ok : balance ctx state who = .ok (value, next))
    (slot : Storage.Slot Auth.ContractId RuntimeVal) :
    Storage.valueAt next.store slot = Storage.valueAt state.store slot := by
  obtain ⟨live, extended, raw, _⟩ := balance_extends_ttl ok
  rw [rawBalance_preserves_valueAt raw slot, (extend_preserves_fields extended).1]

theorem authorized_extends_ttl {ctx : LedgerState.Context} {state next : LedgerState.State}
    {who : Address} {flag : Bool} (ok : authorized ctx state who = .ok (flag, next)) :
    extend ctx state = .ok next ∧ rawAuthorized ctx next who = .ok flag := by
  obtain ⟨live, extended, rest⟩ := successfulBind ok
  obtain ⟨allowed, hRaw, hPure⟩ := successfulBind rest
  cases hPure
  exact ⟨extended, hRaw⟩

theorem balance_invoke_same_ttl {ctx : LedgerState.Context}
    {state directNext invokeNext : LedgerState.State} {who : Address} {value : Int}
    {ret : RuntimeVal} (hDirect : balance ctx state who = .ok (value, directNext))
    (hInvoke : invoke ctx state "balance" [who.value] = .ok (ret, invokeNext)) :
    ret = intValue value ∧ invokeNext = directNext ∧
      invokeNext.contractTtl = directNext.contractTtl := by
  rw [invoke_balance_eq_balance, hDirect] at hInvoke; cases hInvoke; exact ⟨rfl, rfl, rfl⟩

theorem authorized_invoke_same_ttl {ctx : LedgerState.Context}
    {state directNext invokeNext : LedgerState.State} {who : Address} {flag : Bool}
    {ret : RuntimeVal} (hDirect : authorized ctx state who = .ok (flag, directNext))
    (hInvoke : invoke ctx state "authorized" [who.value] = .ok (ret, invokeNext)) :
    ret = .bool flag ∧ invokeNext = directNext ∧
      invokeNext.contractTtl = directNext.contractTtl := by
  rw [invoke_authorized_eq_authorized, hDirect] at hInvoke; cases hInvoke; exact ⟨rfl, rfl, rfl⟩

theorem invoke_decimals (ctx : LedgerState.Context) (state : LedgerState.State) :
    invoke ctx state "decimals" [] = .ok (.u32 7, state) := rfl

theorem invoke_name (ctx : LedgerState.Context) (state : LedgerState.State) (text : SacMetadata.Text)
    (decoded : SacMetadata.metadata ctx.storage state.store = .ok text) :
    invoke ctx state "name" [] = .ok (.string text.name, state) := by simp [invoke, decoded, Except.map]

theorem invoke_symbol (ctx : LedgerState.Context) (state : LedgerState.State) (text : SacMetadata.Text)
    (decoded : SacMetadata.metadata ctx.storage state.store = .ok text) :
    invoke ctx state "symbol" [] = .ok (.string text.symbol, state) := by simp [invoke, decoded, Except.map]

theorem invoke_admin (ctx : LedgerState.Context) (state : LedgerState.State) :
    invoke ctx state "admin" [] = (SacMetadata.administrator ctx.storage state.store).map (·, state) := rfl

theorem initialize_already (ctx : LedgerState.Context) (state : LedgerState.State) (bytes : ByteArray)
    (present : Storage.hasContractData ctx.storage state.store .instance SacMetadata.assetKey = .ok true) :
    initAsset ctx state bytes = .error (.hostError 0 3) := by
  simp [initAsset, present, Except.mapError, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

theorem initialize_invalid_code (ctx : LedgerState.Context) (state : LedgerState.State)
    (bytes : ByteArray) (asset : ContractId.Asset)
    (missing : Storage.hasContractData ctx.storage state.store .instance SacMetadata.assetKey = .ok false)
    (decoded : ContractId.decodeAsset bytes = .ok asset) (invalid : validAsset asset = false) :
    initAsset ctx state bytes = .error (.hostError 8 2) := by
  simp [initAsset, missing, decoded, invalid, Except.mapError, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

theorem allowance_effect (ctx : LedgerState.Context) (state live : LedgerState.State)
    (owner spender : Address) (quantity : Int) (extended : extend ctx state = .ok live)
    (read : SacAllowance.read ctx.storage ctx.time live.store owner.value spender.value = .ok quantity) :
    allowance ctx state owner spender = .ok (quantity, live) := by
  simp [allowance, extended, read, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem approve_effect (ctx : LedgerState.Context) (state checked live : LedgerState.State)
    (owner spender : Address) (quantity : Int) (liveUntil : UInt32)
    (store : LedgerState.Store) (metadata : SacMetadata.Text) (nonnegative : 0 ≤ quantity)
    (authorized : authorize state owner (some ctx) = .ok checked) (extended : extend ctx checked = .ok live)
    (written : SacAllowance.write ctx.storage ctx.time live.store owner.value spender.value
      quantity liveUntil = .ok store)
    (name : SacMetadata.metadata ctx.storage store = .ok metadata) :
    let topics := [symbolValue "approve", owner.value, spender.value, .string metadata.name]
    let payload := .vector [intValue quantity, .u32 liveUntil.toBitVec]
    approve ctx state owner spender quantity liveUntil = .ok
      { live with store, events := Events.record live.events ctx.contractId topics payload } := by
  simp [approve, Int.not_lt.mpr nonnegative, authorized, extended, written, emit, event, name,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem transfer_from_requires_spender (ctx : LedgerState.Context) (state : LedgerState.State)
    (spender owner destination : Address) (quantity : Int) (trap : HostError)
    (nonnegative : 0 ≤ quantity) (denied : authorize state spender (some ctx) = .error trap) :
    transferFrom ctx state spender owner destination quantity = .error trap := by
  simp [transferFrom, Int.not_lt.mpr nonnegative, denied, Bind.bind, Except.bind]

theorem transfer_from_effect (ctx : LedgerState.Context)
    (state checked live debited received : LedgerState.State)
    (spender owner destination : Address) (quantity : Int)
    (allowanceStore : LedgerState.Store) (events : Events.Buffer)
    (nonnegative : 0 ≤ quantity) (authenticated : authorize state spender (some ctx) = .ok checked)
    (extended : extend ctx checked = .ok live)
    (deducted : SacAllowance.spend ctx.storage ctx.time live.store owner.value spender.value
      quantity = .ok allowanceStore)
    (spent : spend ctx { live with store := allowanceStore } owner quantity = .ok debited)
    (credited : receive ctx debited destination quantity = .ok received)
    (emitted : transferEvent ctx received owner destination none quantity = .ok events) :
    transferFrom ctx state spender owner destination quantity = .ok { received with events } := by
  simp [transferFrom, deductAllowance, moveBalances, Int.not_lt.mpr nonnegative, authenticated,
    extended, deducted, spent, credited, emitted, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem burn_native_denied (ctx : LedgerState.Context) (state : LedgerState.State)
    (owner : Address) (delegate : Option Address) (quantity : Int)
    (nonnegative : 0 ≤ quantity) (asset : SacMetadata.asset ctx.storage state.store = .ok .native) :
    burn ctx state owner delegate quantity = .error (.hostError 0 2) := by
  simp [burn, Int.not_lt.mpr nonnegative, asset, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

theorem mint_negative (ctx : LedgerState.Context) (state : LedgerState.State)
    (destination : Address) (quantity : Int) (negative : quantity < 0) :
    mint ctx state destination quantity = .error (.hostError 0 8) := by
  simp [mint, negative, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

theorem mint_rejects_issuer (ctx : LedgerState.Context) (state : LedgerState.State)
    (asset : ContractId.Asset) (issuer : BitVec 256) (quantity : Int)
    (nonnegative : 0 ≤ quantity) (loaded : SacMetadata.asset ctx.storage state.store = .ok asset)
    (isIssuer : SacClassic.isIssuer asset issuer = true) :
    mint ctx state (.account issuer) quantity = .error (.hostError 0 2) := by
  simp [mint, Int.not_lt.mpr nonnegative, rejectIssuer, StellarAsset.isIssuer, withAsset, loaded, isIssuer,
    Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

theorem clawback_ineligible (ctx : LedgerState.Context) (state : LedgerState.State)
    (owner : Address) (quantity : Int) (trap : HostError)
    (nonnegative : 0 ≤ quantity) (ineligible : checkClawbackable ctx state owner = .error trap) :
    clawback ctx state owner quantity = .error trap := by
  simp [clawback, Int.not_lt.mpr nonnegative, ineligible, Bind.bind, Except.bind]

private theorem authorizeAdmin_denied (ctx : LedgerState.Context) (state : LedgerState.State)
    (admin : Address) (trap : HostError)
    (loaded : SacMetadata.administrator ctx.storage state.store = .ok admin.value)
    (denied : authorize state admin (some ctx) = .error trap) :
    authorizeAdmin ctx state = .error trap := by
  cases admin <;> simp [authorizeAdmin, loaded, Address.value, address, denied, Bind.bind, Except.bind]

theorem set_admin_denied (ctx : LedgerState.Context) (state : LedgerState.State)
    (admin successor : Address) (trap : HostError)
    (loaded : SacMetadata.administrator ctx.storage state.store = .ok admin.value)
    (denied : authorize state admin (some ctx) = .error trap) :
    setAdmin ctx state successor = .error trap := by
  simp [setAdmin, authorizeAdmin_denied ctx state admin trap loaded denied, Bind.bind, Except.bind]

theorem set_admin_writes_successor (ctx : LedgerState.Context)
    (state checked live next : LedgerState.State) (admin successor : Address)
    (loaded : SacMetadata.administrator ctx.storage state.store = .ok admin.value)
    (authenticated : authorize state admin (some ctx) = .ok checked)
    (extended : extend ctx checked = .ok live)
    (success : setAdmin ctx state successor = .ok next) :
    SacMetadata.administrator ctx.storage next.store = .ok successor.value := by
  have adminChecked : authorizeAdmin ctx state = .ok (admin, checked) := by
    cases admin <;> simp [authorizeAdmin, loaded, authenticated, Address.value, address,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  simp only [setAdmin, adminChecked, extended, Bind.bind, Except.bind] at success
  cases wrote : Storage.putContractData ctx.storage live.store .instance SacMetadata.adminKey successor.value <;>
    simp [wrote, Except.mapError] at success
  obtain ⟨events, _, hPure⟩ := successfulBind success; cases hPure
  have written := (Storage.put_contract_data_effect _ _ _ _ _ _ wrote).1
  cases successor <;> simp [SacMetadata.administrator, SacMetadata.read,
    Storage.getContractData, Storage.enforce_instance, written, Address.value,
    Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem set_authorized_denied (ctx : LedgerState.Context) (state : LedgerState.State)
    (admin owner : Address) (flag : Bool) (trap : HostError)
    (loaded : SacMetadata.administrator ctx.storage state.store = .ok admin.value)
    (denied : authorize state admin (some ctx) = .error trap) :
    setAuthorized ctx state owner flag = .error trap := by
  simp [setAuthorized, authorizeAdmin_denied ctx state admin trap loaded denied, Bind.bind, Except.bind]

theorem trust_contract (ctx : LedgerState.Context) (state : LedgerState.State) (owner : BitVec 256) :
    trust ctx state (.contract owner) = extend ctx state := by
  cases result : extend ctx state <;> simp [trust, result, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- The SDK balance call can renew instance and balance TTLs. It leaves
every other contract-data slot as it was. -/
theorem balance_call_preserves_signed_authorization {ctx before after check value}
    (who : Address) (ran : invoke ctx before "balance" [who.value] check = .ok (value, after)) :
    after.signedAuthorization = before.signedAuthorization := by
  rw [invoke_balance_eq_balance (check := check)] at ran
  obtain ⟨⟨_, next⟩, read, done⟩ := SacContractBalance.map_eq_ok ran; cases done
  obtain ⟨live, extended, raw, _⟩ := balance_extends_ttl read
  exact (rawBalance_preserves_fields raw).2.1.trans (extend_preserves_fields extended).2.1

theorem balance_call_preserves_other_slots {ctx before after check value}
    (who : Address)
    (success : invoke ctx before "balance" [who.value] check = .ok (value, after))
    (slot : Storage.Slot Auth.ContractId RuntimeVal)
    (outside : ∀ owner, slot ≠ ctx.storage.slot .persistent (SacContractBalance.key owner)) :
    after.store slot = before.store slot := by
  rw [invoke_balance_eq_balance (check := check)] at success
  obtain ⟨⟨_, next⟩, read, done⟩ := SacContractBalance.map_eq_ok success; cases done
  obtain ⟨live, extended, raw, _⟩ := balance_extends_ttl read
  exact (rawBalance_preserves_other_slots raw slot outside).trans (congrFun (extend_preserves_fields extended).1 slot)

/-! ## Self-Transfer Conservation (Regression Check) -/

/-- Self-transfer (`sender = destination`) preserves total balance and non-negativity. -/
theorem transfer_self_preserves_balance {ctx : LedgerState.Context} {state next : LedgerState.State}
    {who : Address} {mux : Option (BitVec 64)} {quantity before : Int}
    (hTransfer : transfer ctx state who who mux quantity = .ok next)
    (hBefore : rawBalance ctx state who = .ok (before, state)) :
    0 ≤ quantity ∧ 0 ≤ before ∧
      ∃ afterState, rawBalance ctx next who = .ok (before, afterState) := by
  obtain ⟨hNonneg, checked, live, spent, received, events, hAuth, hExt, hSpend, hReceive, _, hNext⟩ :=
    transfer_ok_elim hTransfer
  subst hNext
  obtain ⟨hClassicAuth, hNonNonceAuth⟩ := LedgerState.authorizeAddressOpt_default_preserves hAuth
  have hNonTempLive : ∀ slot : Storage.Slot Auth.ContractId RuntimeVal,
      slot.durability ≠ .temporary → live.store slot = state.store slot := fun slot hDur =>
    (extend_preserves_fields hExt).1 ▸ hNonNonceAuth slot fun key hEq =>
      hDur (hEq ▸ LedgerState.nonceSlot_durability key)
  have hClassicLive : live.classic = state.classic := (extend_preserves_fields hExt).2.2.trans hClassicAuth
  cases who with
  | account id =>
    obtain ⟨asset, hAsset1, sc, hD1, hSp⟩ := applyClassic_elim hSpend
    obtain ⟨asset2, hAsset2, rc, hD2, hRc⟩ := applyClassic_elim hReceive
    have hSpStore : spent.store = live.store := hSp ▸ rfl
    have hSpCl : spent.classic = sc := hSp ▸ rfl
    rw [hSpStore] at hAsset2; rw [hSpCl] at hD2
    have hSame : asset2 = asset := Except.ok.inj (hAsset2.symm.trans hAsset1)
    subst asset2
    have hClassicEq : received.classic = state.classic := hRc ▸
      hClassicLive ▸ SacClassic.apply_delta_self_roundtrip (classicContext ctx) asset live.classic sc rc id quantity hNonneg hD1 hD2
    have hRecStore : received.store = live.store := hRc ▸ hSpStore
    obtain ⟨a0, hA0, hBefore⟩ := successfulBind hBefore
    obtain ⟨b0, hBal0, hEq0⟩ := SacContractBalance.map_eq_ok hBefore
    have : b0 = before := (Prod.mk.inj hEq0).1; subst b0
    have hAssetPreserved : SacMetadata.asset ctx.storage received.store = .ok a0 := by
      rw [hRecStore]
      simpa [SacMetadata.asset, SacMetadata.read, Storage.getContractData, Storage.valueAt,
        hNonTempLive (ctx.storage.slot .instance SacMetadata.assetKey) (by simp [Storage.Context.slot])] using hA0
    exact ⟨hNonneg, SacClassic.balance_nonneg hBal0, { received with events }, by
      simp [rawBalance, withAsset, hAssetPreserved, hClassicEq, hBal0, Except.bind, Except.map]⟩
  | contract id =>
    obtain ⟨spentStore, hSpendSt, hSp⟩ := SacContractBalance.map_eq_ok hSpend
    obtain ⟨recStore, hRecSt, hRc⟩ := SacContractBalance.map_eq_ok hReceive
    have hSpStore : spent.store = spentStore := hSp ▸ rfl
    have hRecStore : received.store = recStore := hRc ▸ rfl
    rw [hSpStore] at hRecSt
    obtain ⟨⟨balVal, _⟩, hBal, hEqBal⟩ := SacContractBalance.map_eq_ok hBefore
    have : balVal = before := (Prod.mk.inj hEqBal).1; subst balVal
    unfold SacContractBalance.balance at hBal
    obtain ⟨rawOpt, hReadRaw, hBal⟩ := successfulBind hBal
    have hReadLive : SacContractBalance.readRaw ctx.storage live.store id = .ok rawOpt := by
      simpa [SacContractBalance.readRaw, SacContractBalance.readLedgerSlot, Storage.valueAt,
        hNonTempLive (ctx.storage.slot .persistent (SacContractBalance.key id)) (by simp [Storage.Context.slot])] using hReadRaw
    have hPrev : ∃ prevOpt, SacContractBalance.read ctx.storage live.store id = .ok prevOpt ∧
        prevOpt.elim 0 (·.amount) = before := by
      rcases rawOpt with _ | raw
      · cases hBal; exact ⟨none, by simp [SacContractBalance.read, hReadLive, Bind.bind, Except.bind, Option.mapM, Pure.pure, Except.pure], rfl⟩
      · obtain ⟨_, _, hBal⟩ := successfulBind hBal; obtain ⟨val, hDec, hBal⟩ := successfulBind hBal; cases hBal
        exact ⟨some val, by simp [SacContractBalance.read, hReadLive, hDec, Bind.bind, Except.bind, Option.mapM, Functor.map, Except.map], rfl⟩
    obtain ⟨prevOpt, hReadPrev, hPrevAmt⟩ := hPrev
    obtain ⟨prev1, midOpt, hR1, hMidR, hLe, hMidAmt, _⟩ := SacContractBalance.spend_bal_effect hNonneg hSpendSt
    cases hReadPrev.symm.trans hR1
    obtain ⟨mid2, postVal, hMidR2, _, ⟨post, hBalPost⟩, hPostAmt, _⟩ := SacContractBalance.receive_bal_effect hRecSt
    cases hMidR.symm.trans hMidR2
    have hEqBefore : postVal.amount = before := by omega
    rw [hEqBefore] at hBalPost
    exact ⟨hNonneg, by omega, _, by simp only [rawBalance, hRecStore, hBalPost, Except.map]; rfl⟩

end SorobanLean.Host.StellarAsset
