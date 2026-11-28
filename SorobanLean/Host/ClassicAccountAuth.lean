import SorobanLean.Host.GuestEd25519
import SorobanLean.Host.DelegatedAccountAuth
import SorobanLean.Host.SacClassic

namespace SorobanLean.Host.ClassicAccountAuth

open SorobanLean.Wasm (Trap)

def authenticationError : Trap := .hostError 0 5
def maxSignatures : Nat := 20

structure Signature where
  publicKey : ByteArray
  bytes : ByteArray

def Signature.signer (signature : Signature) : SacClassic.AccountId :=
  BitVec.ofNat 256 (Int256Codec.bigEndianNat signature.publicKey)

def Signature.toValue (signature : Signature) : RuntimeVal :=
  .map [(.symbol "public_key".toUTF8, .bytes signature.publicKey),
    (.symbol "signature".toUTF8, .bytes signature.bytes)]

private def checkName (key : RuntimeVal) (name : String) : Except Trap Unit := do
  let .symbol raw := key | throw (.hostError 8 8)
  unless raw == name.toUTF8 do throw (.hostError 4 2)

private def readFixedBytes (value : RuntimeVal) (size : Nat) : Except Trap ByteArray := do
  let .bytes bytes := value | throw (.hostError 8 8)
  if bytes.size = size then return bytes
  else throw (.hostError 8 9)

/-- The native account signature is a two-field contracttype map. Dense field
    matching completes before either fixed-width byte field is converted. -/
def decodeSignature (value : RuntimeVal) : Except Trap Signature := do
  let .map fields := value | throw (.hostError 8 8)
  let [(keyName, key), (signatureName, signature)] := fields | throw (.hostError 4 9)
  checkName keyName "public_key"
  checkName signatureName "signature"
  return ⟨← readFixedBytes key 32, ← readFixedBytes signature 64⟩

theorem decode_encode_signature (signature : Signature)
    (keySize : signature.publicKey.size = 32) (signatureSize : signature.bytes.size = 64) :
    decodeSignature signature.toValue = .ok signature := by
  cases signature
  simp_all [decodeSignature, Signature.toValue, checkName, readFixedBytes, Bind.bind, Except.bind,
    Pure.pure, Except.pure]

/-- Classic Ed25519 signer weights clamp to 255, including historic entries. -/
def signerWeight (who : SacClassic.AccountId) (account : SacClassic.Account)
    (signer : SacClassic.AccountId) : Nat :=
  if who = signer then account.masterWeight.toNat
  else match account.ed25519Signers.find? (fun entry => entry.1 == signer) with
    | none => 0
    | some (_, weight) => min weight.toNat 255

theorem signerWeight_le (who : SacClassic.AccountId) (account : SacClassic.Account)
    (signer : SacClassic.AccountId) : signerWeight who account signer ≤ 255 := by
  unfold signerWeight
  split
  · have bound := account.masterWeight.toNat_lt
    omega
  · split
    · omega
    · exact Nat.min_le_right _ _

private def comparePublicKeys (before after : ByteArray) : Ordering :=
  ValueOrder.compareValues (.bytes before) (.bytes after)

def checkSignature (who : SacClassic.AccountId) (account : SacClassic.Account)
    (payload : ByteArray) (previous : Option ByteArray) (value : RuntimeVal) :
    Except Trap (ByteArray × Nat) := do
  let sig ← decodeSignature value
  if previous.any (fun key => comparePublicKeys key sig.publicKey != .lt) then
    throw authenticationError
  GuestEd25519.verify sig.publicKey payload sig.bytes
  let weight := signerWeight who account sig.signer
  if weight = 0 then throw authenticationError
  return (sig.publicKey, weight)

def signatureWeight (who : SacClassic.AccountId) (account : SacClassic.Account) (payload : ByteArray) :
    Option ByteArray → List RuntimeVal → Except Trap Nat
  | _, [] => .ok 0
  | previous, sig :: remaining => do
    let (key, weight) ← checkSignature who account payload previous sig
    let rest ← signatureWeight who account payload (some key) remaining
    return weight + rest

theorem check_signature_spec (who : SacClassic.AccountId) (account : SacClassic.Account)
    (payload : ByteArray) (previous : Option ByteArray) (record : RuntimeVal)
    (key : ByteArray) (weight : Nat)
    (checked : checkSignature who account payload previous record = .ok (key, weight)) :
    ∃ sig, decodeSignature record = .ok sig ∧ key = sig.publicKey ∧
      (∀ before, previous = some before → comparePublicKeys before sig.publicKey = .lt) ∧
      GuestEd25519.verify key payload sig.bytes = .ok () ∧
      weight = signerWeight who account sig.signer ∧ 0 < weight ∧ weight ≤ 255 := by
  cases decoded : decodeSignature record with
  | error trap => simp [checkSignature, decoded, Bind.bind, Except.bind] at checked
  | ok sig =>
    by_cases ordered : previous.any (fun before => comparePublicKeys before sig.publicKey != .lt) = true
    · simp [checkSignature, decoded, ordered, Bind.bind, Except.bind, throw] at checked
    · cases verified : GuestEd25519.verify sig.publicKey payload sig.bytes with
      | error trap => simp [checkSignature, decoded, ordered, verified, Bind.bind, Except.bind] at checked
      | ok checkedUnit =>
        cases checkedUnit
        by_cases nonMember : signerWeight who account sig.signer = 0
        · simp [checkSignature, decoded, ordered, verified, nonMember, Bind.bind, Except.bind,
            throw] at checked
        · simp [checkSignature, decoded, ordered, verified, nonMember, Bind.bind, Except.bind,
            Pure.pure, Except.pure] at checked
          rcases checked with ⟨rfl, rfl⟩
          exact ⟨sig, rfl, rfl, fun before eq => by simpa [eq] using ordered, verified, rfl,
            Nat.pos_of_ne_zero nonMember, signerWeight_le who account sig.signer⟩

theorem signatureWeight_le (who : SacClassic.AccountId) (account : SacClassic.Account)
    (payload : ByteArray) (previous : Option ByteArray) (signatures : List RuntimeVal)
    (weight : Nat) (checked : signatureWeight who account payload previous signatures = .ok weight) :
    weight ≤ 255 * signatures.length := by
  induction signatures generalizing previous weight with
  | nil => simp [signatureWeight] at checked; subst weight; simp
  | cons sig rest ih =>
    cases verified : checkSignature who account payload previous sig with
    | error trap => simp [signatureWeight, verified, Bind.bind, Except.bind] at checked
    | ok pair =>
      obtain ⟨key, current⟩ := pair
      cases other : signatureWeight who account payload (some key) rest with
      | error trap => simp [signatureWeight, verified, other, Bind.bind, Except.bind] at checked
      | ok next =>
        simp [signatureWeight, verified, other, Bind.bind, Except.bind, Pure.pure, Except.pure] at checked
        subst weight
        have bound := ih (some key) next other
        obtain ⟨_, _, _, _, _, _, _, currentBound⟩ := check_signature_spec _ _ _ _ _ _ _ verified
        simp
        omega

/-- The account load precedes any signature decoding. The footprint uses the
    same classic account key as native SAC. A missing account here is a storage
    error from load_account. -/
def check (ctx : SacClassic.Context) (state : SacClassic.State) (who : SacClassic.AccountId)
    (payload : ByteArray) (signature : RuntimeVal) : Except Trap Unit := do
  let .vector signatures := signature | throw (.hostError 8 8)
  if signatures.isEmpty || signatures.length > maxSignatures then throw authenticationError
  let some account ← SacClassic.findAccount ctx state who | throw (.hostError 3 3)
  let weight ← signatureWeight who account payload none signatures
  if account.mediumThreshold.toNat ≤ weight then return ()
  else throw authenticationError

theorem check_loaded_account (ctx : SacClassic.Context) (state : SacClassic.State)
    (who : SacClassic.AccountId) (payload : ByteArray) (account : SacClassic.Account)
    (signatures : List RuntimeVal) (weight : Nat)
    (nonempty : signatures.isEmpty = false) (count : signatures.length ≤ maxSignatures)
    (loaded : SacClassic.findAccount ctx state who = .ok (some account))
    (weighted : signatureWeight who account payload none signatures = .ok weight) :
    check ctx state who payload (.vector signatures) = .ok () ↔ account.mediumThreshold.toNat ≤ weight := by
  simp [check, nonempty, Nat.not_lt_of_ge count, loaded, weighted, Bind.bind, Except.bind,
    Pure.pure, Except.pure, throw]

/-- Execute the classic branch of a delegated check using its inherited payload. -/
def delegated (ctx : SacClassic.Context) (state : SacClassic.State) (who : SacClassic.AccountId)
    (request : DelegatedAccountAuth.Check) : Except Trap RuntimeVal :=
  match request.payload with
  | .bytes payload => (check ctx state who payload request.signature).map (fun _ => .void)
  | _ => .error (.hostError 8 8)

theorem delegated_classic_branch (ctx : SacClassic.Context) (state : SacClassic.State)
    (who : SacClassic.AccountId) (signature context : RuntimeVal) (payload : ByteArray) :
    delegated ctx state who ⟨.classicAccount who, .bytes payload, signature, context⟩ =
      (check ctx state who payload signature).map (fun _ => .void) := rfl

end SorobanLean.Host.ClassicAccountAuth
