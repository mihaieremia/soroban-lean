import SorobanLean.Host.SignedAuthorization
import SorobanLean.Host.BudgetDispatch
import SorobanLean.Host.MeteredAuthPayload

namespace SorobanLean.Host.MeteredClassicAuth

open SorobanLean.Wasm (Trap)
open Budget
open ClassicAccountAuth (Signature authenticationError maxSignatures signerWeight)

abbrev Step := ExceptT Trap (StateM Meter)

private def charge (schedule : Schedule) (kind : CostType) (input : Option UInt64) : Step Unit :=
  ExceptT.mk fun start =>
    let (result, reached) := bulkCharge schedule start kind 1 input
    let error : MeterError → Trap
      | .internalError => .hostError 7 7
      | .exceededLimit => .hostError 7 5
    (result.mapError error, reached)

private def visit (schedule : Schedule) : Step Unit := charge schedule 5 none
private def copy (schedule : Schedule) (size : UInt64) : Step Unit := charge schedule 2 (some size)
private def compareBytes (schedule : Schedule) (length : Nat) : Step Unit :=
  charge schedule 3 (some (UInt64.ofNat length))

/-- Protocol 28's byte-object verification after resolving the three
absolute object references. The Env wrapper visits all three arguments
for integrity, then the native verification body visits each as it is used.
The payload length determines the final cost. -/
def verify (schedule : Schedule) (publicKey payload signature : ByteArray) : Step Unit := do
  visit schedule
  visit schedule
  visit schedule
  visit schedule
  charge schedule 9 none
  let some key := Ed25519.decodeKey publicKey | throw GuestEd25519.invalidInput
  visit schedule
  unless signature.size = 64 do throw GuestEd25519.unexpectedSignatureSize
  copy schedule 64
  visit schedule
  charge schedule 10 (some (UInt64.ofNat payload.size))
  unless Ed25519.verifyStrict key payload signature do throw GuestEd25519.invalidInput

private theorem runBind (first : Step α) (next : α → Step β) (start : Meter) :
    (first >>= next).run start =
      match first.run start with
      | (.ok value, reached) => (next value).run reached
      | (.error failure, reached) => (.error failure, reached) := by
  rcases done : first.run start with ⟨outcome, reached⟩
  change first start = (outcome, reached) at done
  cases outcome <;> simp [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk,
    StateT.bind, StateT.pure, Pure.pure, done]

private theorem bindSuccess {first : Step α} {next : α → Step β}
    (ran : (first >>= next).run start = (.ok value, reached)) :
    ∃ input meter, first.run start = (.ok input, meter) ∧ next input meter = (.ok value, reached) := by
  rcases step : first.run start with ⟨result, meter⟩
  rw [runBind, step] at ran
  cases result with
  | error failure => cases ran
  | ok input => exact ⟨input, meter, rfl, ran⟩

theorem verify_success_refines
    (accepted : (verify schedule publicKey payload signature).run start = (.ok (), reached)) :
    GuestEd25519.verify publicKey payload signature = .ok () := by
  unfold verify at accepted
  obtain ⟨_, _, _, accepted⟩ := bindSuccess accepted
  obtain ⟨_, _, _, accepted⟩ := bindSuccess accepted
  obtain ⟨_, _, _, accepted⟩ := bindSuccess accepted
  obtain ⟨_, _, _, accepted⟩ := bindSuccess accepted
  obtain ⟨_, _, _, accepted⟩ := bindSuccess accepted
  cases decoded : Ed25519.decodeKey publicKey with
  | none => rw [decoded] at accepted; cases accepted
  | some key =>
    rw [decoded] at accepted
    obtain ⟨_, _, _, accepted⟩ := bindSuccess accepted
    by_cases sized : signature.size = 64
    · simp only [sized] at accepted
      obtain ⟨_, _, _, accepted⟩ := bindSuccess accepted
      obtain ⟨_, _, _, accepted⟩ := bindSuccess accepted
      obtain ⟨_, _, _, accepted⟩ := bindSuccess accepted
      cases strict : Ed25519.verifyStrict key payload signature with
      | false => simp only [strict, Bool.false_eq_true] at accepted; cases accepted
      | true => exact (GuestEd25519.verify_success _ _ _).mpr ⟨key, decoded, strict⟩
    · simp only [sized] at accepted
      obtain ⟨_, _, pending, _⟩ := bindSuccess accepted
      cases pending

private def require (condition : Prop) [Decidable condition] (failure : Trap) : Step Unit :=
  if condition then pure () else throw failure

private theorem required {condition : Prop} [Decidable condition] {failure : Trap}
    (ran : (require condition failure).run start = (.ok value, reached)) : condition := by
  unfold require at ran
  split at ran
  · assumption
  · cases ran

private def compareField (schedule : Schedule) (observed : RuntimeVal) (expected : String) : Step Unit := do
  let .symbol symbol := observed | throw (.hostError 8 8)
  (if (SymbolCodec.encodeSmall symbol).isOk then pure () else visit schedule)
  compareBytes schedule (min symbol.size expected.utf8ByteSize)
  require (symbol == expected.toUTF8) (.hostError 4 2)

private def readField (schedule : Schedule) (value : RuntimeVal) (size : Nat) : Step ByteArray := do
  let .bytes bytes := value | throw (.hostError 8 8)
  visit schedule
  visit schedule
  if bytes.size = size then return bytes
  else throw (.hostError 8 9)

/-- Macro-generated AccountEd25519Signature conversion. Both fields' names
are checked before the individual BytesN conversions run. -/
def decodeSignature (schedule : Schedule) (value : RuntimeVal) : Step Signature := do
  let .map fields := value | throw (.hostError 8 8)
  visit schedule
  let [(firstName, first), (secondName, second)] := fields | throw (.hostError 4 9)
  copy schedule 16
  -- Two entries, each (Val, Val) with the tuple's 8-byte overhead.
  copy schedule 48
  compareField schedule firstName "public_key"
  -- Dense map unpack compares consecutive query keys before matching the latter.
  compareBytes schedule 9
  compareField schedule secondName "signature"
  return ⟨← readField schedule first 32, ← readField schedule second 64⟩

private theorem compared_field
    (ran : (compareField schedule observed expected).run start = (.ok (), reached)) :
    observed = .symbol expected.toUTF8 := by
  unfold compareField at ran
  split at ran
  · obtain ⟨_, _, _, ran⟩ := bindSuccess ran
    obtain ⟨_, _, _, ran⟩ := bindSuccess ran
    rw [eq_of_beq (required ran)]
  · cases ran

private theorem read_field
    (ran : (readField schedule value size).run start = (.ok bytes, reached)) :
    value = .bytes bytes ∧ bytes.size = size := by
  unfold readField at ran
  split at ran
  · obtain ⟨_, _, _, ran⟩ := bindSuccess ran
    obtain ⟨_, _, _, ran⟩ := bindSuccess ran
    split at ran
    · rename_i sized
      cases ran
      exact ⟨rfl, sized⟩
    · cases ran
  · cases ran

theorem decoded_signature_refines
    (ran : (decodeSignature schedule value).run start = (.ok signature, reached)) :
    ClassicAccountAuth.decodeSignature value = .ok signature := by
  unfold decodeSignature at ran
  split at ran
  · obtain ⟨_, _, _, ran⟩ := bindSuccess ran
    split at ran
    · obtain ⟨_, _, _, ran⟩ := bindSuccess ran
      obtain ⟨_, _, _, ran⟩ := bindSuccess ran
      obtain ⟨_, _, firstKey, ran⟩ := bindSuccess ran
      obtain ⟨_, _, _, ran⟩ := bindSuccess ran
      obtain ⟨_, _, secondKey, ran⟩ := bindSuccess ran
      obtain ⟨leftBytes, _, first, ran⟩ := bindSuccess ran
      obtain ⟨rightBytes, _, second, ran⟩ := bindSuccess ran
      have same : (⟨leftBytes, rightBytes⟩ : Signature) = signature :=
        Except.ok.inj (congrArg Prod.fst ran)
      subst signature
      obtain ⟨rfl, leftLength⟩ := read_field first
      obtain ⟨rfl, rightLength⟩ := read_field second
      rw [compared_field firstKey, compared_field secondKey]
      exact ClassicAccountAuth.decode_encode_signature ⟨leftBytes, rightBytes⟩ leftLength rightLength
    · cases ran
  · cases ran

private def checkKeyOrder (schedule : Schedule) (previous : Option ByteArray) (next : ByteArray) : Step Unit := do
  if let some previous := previous then
    visit schedule
    visit schedule
    visit schedule
    visit schedule
    compareBytes schedule (min previous.size next.size)
    require (ClassicAccountAuth.comparePublicKeys previous next = .lt) authenticationError

private theorem accepted_key_order
    (ran : (checkKeyOrder schedule previous next).run start = (.ok (), reached)) :
    (previous.any fun key => ClassicAccountAuth.comparePublicKeys key next != .lt) = false := by
  cases previous with
  | none => rfl
  | some key =>
    unfold checkKeyOrder at ran
    obtain ⟨_, _, _, ran⟩ := bindSuccess ran
    obtain ⟨_, _, _, ran⟩ := bindSuccess ran
    obtain ⟨_, _, _, ran⟩ := bindSuccess ran
    obtain ⟨_, _, _, ran⟩ := bindSuccess ran
    obtain ⟨_, _, _, ran⟩ := bindSuccess ran
    have ordered := required ran
    simp [ordered]


private def checkResultIntegrity (schedule : Schedule) (value : RuntimeVal) : Step Unit :=
  match GuestInt256.encode #[] value with
  | .error error => throw error
  | .ok (wire, _) => if (Value.rawTag wire).isObject then visit schedule else pure ()

private def checkSignature (schedule : Schedule) (who : SacClassic.AccountId) (account : SacClassic.Account)
    (payload : ByteArray) (previous : Option ByteArray) (value : RuntimeVal) : Step (ByteArray × Nat) := do
  -- Env forwarding validates the vector argument and the returned Val.
  visit schedule
  visit schedule
  copy schedule 8
  checkResultIntegrity schedule value
  let sig ← decodeSignature schedule value
  checkKeyOrder schedule previous sig.publicKey
  verify schedule sig.publicKey payload sig.bytes
  -- BytesN::to_array visits and copies the key. Signer membership first
  -- clones the Uint256 for the master-key comparison.
  visit schedule
  copy schedule 32
  copy schedule 32
  let weight := signerWeight who account sig.signer
  require (weight ≠ 0) authenticationError
  return (sig.publicKey, weight)

private theorem checked_signature_refines
    (ran : (checkSignature schedule who account payload previous value).run start = (.ok result, reached)) :
    ClassicAccountAuth.checkSignature who account payload previous value = .ok result := by
  unfold checkSignature at ran
  obtain ⟨_, _, _, ran⟩ := bindSuccess ran
  obtain ⟨_, _, _, ran⟩ := bindSuccess ran
  obtain ⟨_, _, _, ran⟩ := bindSuccess ran
  obtain ⟨_, _, _, ran⟩ := bindSuccess ran
  obtain ⟨sig, _, decoded, ran⟩ := bindSuccess ran
  obtain ⟨_, _, ordered, ran⟩ := bindSuccess ran
  obtain ⟨_, _, verified, ran⟩ := bindSuccess ran
  obtain ⟨_, _, _, ran⟩ := bindSuccess ran
  obtain ⟨_, _, _, ran⟩ := bindSuccess ran
  obtain ⟨_, _, _, ran⟩ := bindSuccess ran
  obtain ⟨_, _, positive, ran⟩ := bindSuccess ran
  have same : (sig.publicKey, signerWeight who account sig.signer) = result :=
    Except.ok.inj (congrArg Prod.fst ran)
  subst result
  simp [ClassicAccountAuth.checkSignature, decoded_signature_refines decoded, accepted_key_order ordered,
    verify_success_refines verified, required positive, Bind.bind, Except.bind, Pure.pure, Except.pure]

private def weight (schedule : Schedule) (who : SacClassic.AccountId) (account : SacClassic.Account)
    (payload : ByteArray) : Option ByteArray → List RuntimeVal → Step Nat
  | _, [] => pure 0
  | previous, record :: rest => do
    let (key, current) ← checkSignature schedule who account payload previous record
    return current + (← weight schedule who account payload (some key) rest)

/-- Account authentication with native signature-vector metering. The
classic-account callback starts after LedgerKey allocation. It resolves
the enforcing read, lazy decoding and account cloning. -/
def check (schedule : Schedule) (loadAccount : SacClassic.AccountId → Step (Option SacClassic.Account))
    (who : SacClassic.AccountId) (payload : ByteArray) (signature : RuntimeVal) : Step Unit := do
  let .vector signatures := signature | throw (.hostError 8 8)
  visit schedule
  visit schedule
  require (!(signatures.isEmpty || signatures.length > maxSignatures)) authenticationError
  charge schedule 1 (some 152)
  let some account ← loadAccount who | throw (.hostError 3 3)
  let verifiedWeight ← weight schedule who account payload none signatures
  require (account.mediumThreshold.toNat ≤ verifiedWeight) authenticationError

private theorem reached_weight_refines (signatures : List RuntimeVal)
    (ran : (weight schedule who account payload previous signatures).run start = (.ok total, reached)) :
    ClassicAccountAuth.signatureWeight who account payload previous signatures = .ok total := by
  induction signatures generalizing previous start total with
  | nil => cases ran; rfl
  | cons record rest ih =>
    unfold weight at ran
    obtain ⟨⟨key, current⟩, _, checked, ran⟩ := bindSuccess ran
    obtain ⟨computed, _, tail, ran⟩ := bindSuccess ran
    cases ran
    simp [ClassicAccountAuth.signatureWeight, checked_signature_refines checked, ih tail,
      Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- Every metered success satisfies the existing classic account theorem
on the same selected account, signature records and payload. The callback
supplies only the account read and its reached meter. -/
theorem check_success_refines
    (loadAgrees : ∀ account start reached, (loadAccount who).run start = (.ok account, reached) →
      SacClassic.findAccount ctx ledger who = .ok account)
    (ran : (check schedule loadAccount who payload signature).run start = (.ok (), reached)) :
    ClassicAccountAuth.check ctx ledger who payload signature = .ok () := by
  unfold check at ran
  split at ran
  · rename_i _ signatures
    obtain ⟨_, _, _, ran⟩ := bindSuccess ran
    obtain ⟨_, _, _, ran⟩ := bindSuccess ran
    obtain ⟨_, _, count, ran⟩ := bindSuccess ran
    obtain ⟨_, _, _, ran⟩ := bindSuccess ran
    obtain ⟨account, _, loaded, ran⟩ := bindSuccess ran
    cases account with
    | none => cases ran
    | some account =>
      obtain ⟨total, _, weighted, ran⟩ := bindSuccess ran
      have enough := required ran
      have lengthOk : (signatures.isEmpty || decide (signatures.length > maxSignatures)) = false := by
        simpa using required count
      simp [ClassicAccountAuth.check, lengthOk, loadAgrees _ _ _ loaded, reached_weight_refines _ weighted,
        Bind.bind, Except.bind, Pure.pure, Except.pure, enough]
  · cases ran

/-- Meter the XDR writer, digest and digest object for represented contract
invocation trees. Selection and context construction retain their existing
typed projections. -/
def meterPayload (schedule : Schedule) (ctx : SignedAuthorization.Context)
    (credential : SignedAuthorization.AddressCredential) (root : AuthPayload.Invocation) : Step Unit := do
  let domain := credential.domain
  if let (some preparation, some chunks) :=
      (MeteredAuthPayload.preparationCharges domain root, MeteredAuthPayload.writes domain root) then
    MeteredAuthPayload.prepare schedule preparation
    let bytes ← ExceptT.mk fun start =>
      (AuthPayload.preimage ctx.network domain credential.nonce credential.expiration root, start)
    MeteredAuthPayload.execute schedule chunks bytes.size

/-- Same selection and nonce decision as the pure authorizer. A selected
signed credential pays its payload stage before the signer runs. -/
def beforeNonce (ctx : SignedAuthorization.Context)
    (authenticate : SignedAuthorization.State Effects → SignedAuthorization.Check →
      Step (SignedAuthorization.State Effects))
    (state : SignedAuthorization.State Effects) (address : StrKey.Address) (args : Auth.Args RuntimeVal)
    (payloadMeter : SignedAuthorization.AddressCredential → AuthPayload.Invocation → Step Unit :=
      fun _ _ => pure ()) :
    Step (SignedAuthorization.Decision Effects) :=
  SignedAuthorization.authorizeBeforeNonceWith ctx
    (fun credential root prepared next => do
      (payloadMeter credential root).adapt SignedAuthorization.authenticationTrap
      let request ← ExceptT.mk fun start => (prepared.mapError SignedAuthorization.authenticationTrap, start)
      next request)
    (fun pending request => (authenticate pending request).adapt SignedAuthorization.authenticationTrap)
    state address args

private theorem adapt_success {operation : Step α} {translate : Trap → Trap}
    (ran : (operation.adapt translate).run start = (.ok value, reached)) :
    operation.run start = (.ok value, reached) := by
  rcases status : operation.run start with ⟨result, meter⟩
  change operation start = _ at status
  cases result with
  | error failure =>
    simp [ExceptT.adapt, ExceptT.mk, ExceptT.run, StateT.map, Functor.map, status, Except.mapError] at ran
    cases ran
  | ok input =>
    simpa [ExceptT.adapt, ExceptT.mk, ExceptT.run, StateT.map, Functor.map, status, Except.mapError] using ran

theorem before_nonce_success_refines {Effects : Type}
    {metered : SignedAuthorization.State Effects → SignedAuthorization.Check →
      Step (SignedAuthorization.State Effects)}
    {authenticate : SignedAuthorization.Authenticate Effects} {state : SignedAuthorization.State Effects}
    {decision : SignedAuthorization.Decision Effects}
    (agrees : ∀ pending request checked start reached,
      (metered pending request).run start = (.ok checked, reached) →
      authenticate pending request = .ok checked)
    (ran : (beforeNonce ctx metered state address args (payloadMeter := payloadMeter)).run start =
      (.ok decision, reached)) :
    SignedAuthorization.authorizeBeforeNonce ctx authenticate state address args = .ok decision := by
  unfold SignedAuthorization.authorizeBeforeNonce
  unfold beforeNonce at ran
  unfold SignedAuthorization.authorizeBeforeNonceWith at ran ⊢
  by_cases empty : state.frames.isEmpty = true
  · simp only [empty, ite_true] at ran
    obtain ⟨_, _, rejected, _⟩ := bindSuccess ran
    cases rejected
  · simp [empty] at ran ⊢
    split at ran
    · cases ran
      simp [Pure.pure, Except.pure]
    · split at ran
      · rename_i _ tracker _
        by_cases verified : tracker.verified = true
        · simp [verified] at ran ⊢
          exact congrArg Prod.fst ran
        · simp [verified] at ran ⊢
          split at ran
          · cases ran
            rfl
          · obtain ⟨_, _, _, ran⟩ := bindSuccess ran
            obtain ⟨request, _, prepared, ran⟩ := bindSuccess ran
            obtain ⟨checked, _, authenticated, finished⟩ := bindSuccess ran
            have computed := congrArg Prod.fst prepared
            change (Except.mapError SignedAuthorization.authenticationTrap _ :
              Except Trap SignedAuthorization.Check) = .ok request at computed
            have accepted := agrees _ _ _ _ _ (adapt_success authenticated)
            simp only [Bind.bind, Except.bind, computed]
            rw [accepted]
            cases finished
            rfl
      · cases ran

end SorobanLean.Host.MeteredClassicAuth
