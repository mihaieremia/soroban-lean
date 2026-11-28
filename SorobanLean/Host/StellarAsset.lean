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

private def applyClassic (ctx : GuestLedger.Context) (state : GuestLedger.State) (id : BitVec 256)
    (quantity delta : Int) : Except Trap GuestLedger.State :=
  withAsset ctx state fun asset => do
    let classic := classicContext ctx
    unless ← SacClassic.authorized classic asset state.classic id do throw (.hostError 0 11)
    if quantity > SacClassic.maxI64 then throw SacClassic.amountOverflow
    let classic ← SacClassic.applyDelta classic asset state.classic id delta
    return { state with classic }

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

private def isIssuer (ctx : GuestLedger.Context) (state : GuestLedger.State) (who : Address) :
    Except Trap Bool :=
  withAsset ctx state fun asset =>
    pure (match who with | .account id => SacClassic.isIssuer asset id | .contract _ => false)

def amountData (quantity : Int) : Option (BitVec 64) → RuntimeVal
  | none => intValue quantity
  | some id => .map [(symbolValue "amount", intValue quantity), (symbolValue "to_muxed_id", .u64 id)]

def transferEvent (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (sender destination : Address) (mux : Option (BitVec 64)) (quantity : Int) : Except Trap GuestEvents.Buffer := do
  let data := amountData quantity mux
  let transfer := ([symbolValue "transfer", sender.value, destination.value], data)
  let (topics, payload) ←
    if sender = destination then pure transfer
    else if ← isIssuer ctx state sender then pure ([symbolValue "mint", destination.value], data)
    else if ← isIssuer ctx state destination then pure ([symbolValue "burn", sender.value], intValue quantity)
    else pure transfer
  let metadata ← SacMetadata.metadata ctx.storage state.store
  return GuestEvents.record state.events ctx.contractId (topics ++ [.string metadata.name]) payload

def transfer (ctx : GuestLedger.Context) (state : GuestLedger.State) (sender destination : Address)
    (mux : Option (BitVec 64)) (quantity : Int) : Except Trap GuestLedger.State := do
  if quantity < 0 then throw (.hostError 0 8)
  let checked ← authorize state sender
  let live ← extend ctx checked
  let spent ← spend ctx live sender quantity
  let received ← receive ctx spent destination quantity
  let events ← transferEvent ctx received sender destination mux quantity
  return { received with events }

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

def invoke (ctx : GuestLedger.Context) (state : GuestLedger.State) :
    String → List RuntimeVal → Except Trap (RuntimeVal × GuestLedger.State)
  | "transfer", [sender, destination, raw] => do
    let sender ← address sender
    let (destination, mux) ← recipient destination
    let value ← amount raw
    return (.void, ← transfer ctx state sender destination mux value)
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
  | "transfer", _ | "balance", _ | "authorized", _ | "decimals", _
  | "name", _ | "symbol", _ | "admin", _ | "init_asset", _ => .error (.hostError 2 9)
  | "allowance", _ | "approve", _ | "transfer_from", _ | "burn", _ | "burn_from", _
  | "mint", _ | "clawback", _ | "set_authorized", _ | "set_admin", _ | "trust", _ =>
    .error .unsupportedImport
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
  simp [transfer, Int.not_lt.mpr nonnegative, authentication, ttl, debit, credit, emitted,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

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
  simp [spend, applyClassic, withAsset, asset, SacClassic.authorized, SacClassic.issuer,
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

end SorobanLean.Host.StellarAsset
