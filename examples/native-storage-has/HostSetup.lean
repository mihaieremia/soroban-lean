import NativeStorageHas.ResourceXdr
import SorobanLean.Host.AuthorizationXdr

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
structure Effects (Authorization Function Installed Dispatch : Type) where
  begin : RestoredKeys → Rows (Option Bridge.Entry) → Step Unit
  decodeAuthorization : ByteArray → Except HostError Authorization
  setSource : AccountId → Step Unit
  setLedger : Step Unit
  setAuthorization : AccountId → List Authorization → Step Installed
  setPrng : ByteArray → Step Unit
  dispatch : Installed → Function → Step Dispatch

/-- Use the shared decoder on contract-call trees. A separate reader
handles authorization kinds outside that domain. -/
def decodeAuthorizationOr (remaining : ByteArray → Except HostError (ScValDecode.Parsed SignedAuthorization.Grant))
    (bytes : ByteArray) : Except HostError (ScValDecode.Parsed SignedAuthorization.Grant) :=
  match AuthorizationXdr.decode bytes with
  | .ok grant => .ok grant
  | .error .exceededLimit => .error ⟨2, 5⟩
  | .error .invalidInput => .error ⟨8, 2⟩
  | .error _ => remaining bytes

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

private def chargeContainer (schedule : Schedule) (header rowSize : UInt64) (count : Nat) : Step Unit := do
  let rowBytes := satMul rowSize (UInt64.ofNat count)
  charge schedule MapLookupMir.kind KeyAllocationMir.iterations header
  charge schedule KeyAllocationMir.kind KeyAllocationMir.iterations rowBytes
  charge schedule MapLookupMir.kind KeyAllocationMir.iterations rowBytes

/-- Enforcing manager capacity copies the Vec header and allocates and
copies RefCell<AccountAuthorizationTracker> rows (320 plus 8 bytes). -/
def chargeAuthorizationTrackerCapacity (schedule : Schedule) (count : Nat) : Step Unit :=
  chargeContainer schedule 24 328 count

/-- The exact-size iterator charges the Result<Vec<_>, HostError>
container and Result<AuthorizationEntry, HostError> rows before decoding. -/
def collectAuthorization (schedule : Schedule)
    (decode : ByteArray → Except HostError Authorization) (encoded : List ByteArray) : Step (List Authorization) := do
  chargeContainer schedule 40 400 encoded.length
  encoded.mapM (meteredXdr schedule decode)

private theorem decoded_authorizations_in_order
    (decode : ByteArray → Except HostError Authorization) (encoded : List ByteArray)
    (ran : (encoded.mapM (meteredXdr schedule decode)).run start =
      (.ok grants, reached)) :
    List.Forall₂ (fun bytes grant => decode bytes = .ok grant) encoded grants := by
  induction encoded generalizing start grants with
  | nil =>
    simp only [List.mapM_nil] at ran
    cases ran
    exact .nil
  | cons bytes tail ih =>
    rw [List.mapM_cons] at ran
    obtain ⟨grant, _, decoded, ran⟩ := StorageAdmission.bind_success ran
    obtain ⟨grants, _, decodedTail, ran⟩ := StorageAdmission.bind_success ran
    cases ran
    exact .cons (StorageAdmission.metered_xdr_success decoded).2 (ih decodedTail)

theorem collected_authorizations_in_order
    (ran : (collectAuthorization schedule decode encoded).run start = (.ok grants, reached)) :
    List.Forall₂ (fun bytes grant => decode bytes = .ok grant) encoded grants := by
  unfold collectAuthorization at ran
  obtain ⟨_, _, _, ran⟩ := StorageAdmission.bind_success ran
  exact decoded_authorizations_in_order decode encoded ran

def seedPrng (schedule : Schedule) (setPrng : ByteArray → Step Unit) (seed : ByteArray) : Step Unit := do
  unless seed.size = 32 do throw ⟨2, 7⟩
  charge schedule 8 2 64
  setPrng seed

/-- Protocol 28's post-snapshot setup. Dispatch represents the remaining
Host work after PRNG initialization, including optional hook changes. -/
def prepare (schedule : Schedule) (input : Inputs) (effects : Effects Authorization Function Installed Dispatch)
    (decodeFunction : ByteArray → Except HostError Function) (restored : RestoredKeys) (snapshot : Rows (Option Bridge.Entry)) : Step Dispatch := do
  effects.begin restored snapshot
  let authorization ← collectAuthorization schedule effects.decodeAuthorization input.authorizations
  let hostFunction ← meteredXdr schedule decodeFunction input.hostFunction
  let source ← meteredXdr schedule ResourceXdr.decodeSourceAccount input.sourceAccount
  effects.setSource source
  effects.setLedger
  let installed ← effects.setAuthorization source authorization
  seedPrng schedule effects.setPrng input.seed
  effects.dispatch installed hostFunction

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

theorem authorization_decode_failure_precedes_function
    {effects : Effects Authorization Function Installed Dispatch}
    (begun : (effects.begin restored snapshot).run start = (.ok (), initialized))
    (rejected : (collectAuthorization schedule effects.decodeAuthorization input.authorizations).run
      initialized = (.error error, reached)) :
    (prepare schedule input effects decodeFunction restored snapshot).run start = (.error error, reached) := by
  change effects.begin restored snapshot start = _ at begun
  change collectAuthorization schedule effects.decodeAuthorization input.authorizations initialized = _ at rejected
  simp only [prepare, Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind, begun,
    ExceptT.bindCont, rejected]
  rfl

theorem function_failure_precedes_source_and_dispatch
    {effects : Effects Authorization Function Installed Dispatch}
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
    {effects : Effects Authorization Function Installed Dispatch}
    (ran : (prepare schedule input effects decodeFunction restored snapshot).run start = (.ok result, reached)) :
    ∃ (source : AccountId) (hostFunction : Function) (grants : List Authorization)
      (installed : Installed) (authMeter decodedMeter installMeter installedMeter dispatchMeter : Meter),
      (collectAuthorization schedule effects.decodeAuthorization input.authorizations).run authMeter =
        (.ok grants, decodedMeter) ∧
      ResourceXdr.decodeSourceAccount input.sourceAccount = .ok source ∧
      decodeFunction input.hostFunction = .ok hostFunction ∧
      (effects.setAuthorization source grants).run installMeter = (.ok installed, installedMeter) ∧
      (effects.dispatch installed hostFunction).run dispatchMeter = (.ok result, reached) := by
  unfold prepare at ran
  obtain ⟨_, authMeter, _, ran⟩ := StorageAdmission.bind_success ran
  obtain ⟨grants, decodedMeter, authDecoded, ran⟩ := StorageAdmission.bind_success ran
  obtain ⟨hostFunction, _, decodedFunction, ran⟩ := StorageAdmission.bind_success ran
  obtain ⟨source, _, decodedSource, ran⟩ := StorageAdmission.bind_success ran
  obtain ⟨_, _, _, ran⟩ := StorageAdmission.bind_success ran
  obtain ⟨_, installMeter, _, ran⟩ := StorageAdmission.bind_success ran
  obtain ⟨installed, installedMeter, installedOk, ran⟩ := StorageAdmission.bind_success ran
  obtain ⟨_, dispatchMeter, _, dispatched⟩ := StorageAdmission.bind_success ran
  exact ⟨source, hostFunction, grants, installed, authMeter, decodedMeter, installMeter, installedMeter,
    dispatchMeter, authDecoded, (StorageAdmission.metered_xdr_success decodedSource).2,
    (StorageAdmission.metered_xdr_success decodedFunction).2, installedOk, dispatched⟩

end NativeStorageHas.HostSetup
