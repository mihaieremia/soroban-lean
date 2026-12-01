import NativeStorageHas.ResourceXdr
import SorobanLean.Host.InvokeContractXdr

namespace NativeStorageHas.HostSetup

open SorobanLean.Host
open SorobanLean.Host.Budget
open Code.host.error (HostError)
open Code.stellar_xdr.generated.account_id (AccountId)
open StorageAdmission (Rows Step RestoredKeys meteredXdr)

/-- Encoded inputs the Host processes after constructing its storage snapshot. -/
structure Inputs where
  authorizations : List ByteArray
  hostFunction : ByteArray
  sourceAccount : ByteArray
  seed : ByteArray

/-- Parsers and state transitions outside the metered setup model. Decoded
values are passed to their consumers in the native invocation order. -/
structure Effects (Authorization Function Dispatch : Type) where
  begin : RestoredKeys → Rows (Option Bridge.Entry) → Step Unit
  decodeAuthorization : ByteArray → Except HostError Authorization
  setSource : AccountId → Step Unit
  setLedger : Step Unit
  setAuthorization : List Authorization → Step Unit
  setPrng : ByteArray → Step Unit
  dispatch : Function → Step Dispatch

def Effects.withDispatch (effects : Effects Authorization Function Dispatch)
    (dispatch : Function → Step Result) : Effects Authorization Function Result :=
  { effects with dispatch }

/-- Host error conversion for the contract-invocation reader. Other public
HostFunction arms are outside the contract-invocation model. -/
def decodeInvocation (bytes : ByteArray) : Except HostError InvokeContractXdr.Invocation :=
  (InvokeContractXdr.decode bytes).mapError fun
    | .exceededLimit => ⟨2, 5⟩
    | .invalidInput => ⟨8, 2⟩
    | _ => ⟨8, 8⟩

private def charge (schedule : Schedule) (kind : CostType) (iterations input : UInt64) : Step Unit :=
  ExceptT.mk fun start =>
    let (result, reached) := bulkCharge schedule start kind iterations (some input)
    (result.mapError MapLookup.meterError, reached)

/-- The exact-size iterator charges the Result<Vec<_>, HostError>
container and Result<AuthorizationEntry, HostError> rows before decoding. -/
def collectAuthorization (schedule : Schedule)
    (decode : ByteArray → Except HostError Authorization) (encoded : List ByteArray) : Step (List Authorization) := do
  let rowBytes := satMul 400 (UInt64.ofNat encoded.length)
  charge schedule MapLookupMir.kind KeyAllocationMir.iterations 40
  charge schedule KeyAllocationMir.kind KeyAllocationMir.iterations rowBytes
  charge schedule MapLookupMir.kind KeyAllocationMir.iterations rowBytes
  encoded.mapM (meteredXdr schedule decode)

def seedPrng (schedule : Schedule) (setPrng : ByteArray → Step Unit) (seed : ByteArray) : Step Unit := do
  unless seed.size = 32 do throw ⟨2, 7⟩
  charge schedule 8 2 64
  setPrng seed

/-- Protocol 28's post-snapshot setup. Dispatch represents the remaining
Host work after PRNG initialization, including optional hook changes. -/
def prepare (schedule : Schedule) (input : Inputs) (effects : Effects Authorization Function Dispatch)
    (decodeFunction : ByteArray → Except HostError Function) (restored : RestoredKeys) (snapshot : Rows (Option Bridge.Entry)) : Step Dispatch := do
  effects.begin restored snapshot
  let authorization ← collectAuthorization schedule effects.decodeAuthorization input.authorizations
  let hostFunction ← meteredXdr schedule decodeFunction input.hostFunction
  let source ← meteredXdr schedule ResourceXdr.decodeSourceAccount input.sourceAccount
  effects.setSource source
  effects.setLedger
  effects.setAuthorization authorization
  seedPrng schedule effects.setPrng input.seed
  effects.dispatch hostFunction

theorem invalid_seed_precedes_hash (invalid : seed.size ≠ 32) :
    (seedPrng schedule setPrng seed).run start = (.error ⟨2, 7⟩, start) := by
  simp [seedPrng, invalid]
  rfl

theorem seed_hash_failure_skips_installation {failure : MeterError}
    (valid : seed.size = 32)
    (failed : bulkCharge schedule start 8 2 (some 64) = (.error failure, reached)) :
    (seedPrng schedule setPrng seed).run start = (.error (MapLookup.meterError failure), reached) := by
  simp [seedPrng, valid, charge, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run,
    ExceptT.mk, StateT.bind, StateT.pure, Pure.pure, failed, Except.mapError]

theorem function_failure_precedes_source_and_dispatch
    {effects : Effects Authorization Function Dispatch}
    (begun : (effects.begin restored snapshot).run start = (.ok (), initialized))
    (decoded : (collectAuthorization schedule effects.decodeAuthorization input.authorizations).run
      initialized = (.ok entries, afterAuth))
    (rejected : (meteredXdr schedule decodeFunction input.hostFunction).run afterAuth = (.error error, reached)) :
    (prepare schedule input effects decodeFunction restored snapshot).run start = (.error error, reached) := by
  change effects.begin restored snapshot start = _ at begun
  change collectAuthorization schedule effects.decodeAuthorization input.authorizations initialized = _ at decoded
  change meteredXdr schedule decodeFunction input.hostFunction afterAuth = _ at rejected
  simp only [prepare, Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind, begun,
    ExceptT.bindCont, decoded, rejected]
  rfl

theorem prepared_dispatch_uses_decoded_inputs
    {effects : Effects Authorization Function Dispatch}
    (ran : (prepare schedule input effects decodeFunction restored snapshot).run start = (.ok result, reached)) :
    ∃ (source : AccountId) (hostFunction : Function) (dispatchMeter : Meter),
      ResourceXdr.decodeSourceAccount input.sourceAccount = .ok source ∧
      decodeFunction input.hostFunction = .ok hostFunction ∧
      (effects.dispatch hostFunction).run dispatchMeter = (.ok result, reached) := by
  unfold prepare at ran
  obtain ⟨_, _, _, ran⟩ := StorageAdmission.bind_success ran
  obtain ⟨_, _, _, ran⟩ := StorageAdmission.bind_success ran
  obtain ⟨hostFunction, _, decodedFunction, ran⟩ := StorageAdmission.bind_success ran
  obtain ⟨source, _, decodedSource, ran⟩ := StorageAdmission.bind_success ran
  obtain ⟨_, _, _, ran⟩ := StorageAdmission.bind_success ran
  obtain ⟨_, _, _, ran⟩ := StorageAdmission.bind_success ran
  obtain ⟨_, _, _, ran⟩ := StorageAdmission.bind_success ran
  obtain ⟨_, dispatchMeter, _, dispatched⟩ := StorageAdmission.bind_success ran
  exact ⟨source, hostFunction, dispatchMeter, (StorageAdmission.metered_xdr_success decodedSource).2,
    (StorageAdmission.metered_xdr_success decodedFunction).2, dispatched⟩

end NativeStorageHas.HostSetup
