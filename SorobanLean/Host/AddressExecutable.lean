import SorobanLean.Host.ContractTtl
import SorobanLean.Host.StrKey

namespace SorobanLean.Host.AddressExecutable

inductive Executable where
  | wasm (hash : ContractTtl.Hash)
  | stellarAsset
  | account
  deriving DecidableEq, Repr

/-- The result of the account storage lookup, including any footprint error. -/
abbrev Accounts := BitVec 256 → Except Storage.Error Bool

def lookup (accounts : Accounts) (ctx : ContractTtl.Context) (state : ContractTtl.State) :
    StrKey.Address → Except ContractTtl.Error (Option Executable)
  | .account key => do
    let present ← (accounts key).mapError .storage
    return if present then some .account else none
  | .contract contractId => do
    let slot := ContractTtl.slot (.instance contractId)
    (Storage.enforce ctx slot .readOnly).mapError .storage
    match Storage.valueAt state slot with
    | none => return none
    | some (.instance (.wasm hash)) => return some (.wasm hash)
    | some (.instance .stellarAsset) => return some .stellarAsset
    | some (.instance (.externalRef reference)) =>
      return some (.wasm (← ContractTtl.resolveReference ctx state reference))
    | some _ => throw (.storage .storageInternalError)

/-- SDK AddressExecutable is encoded as a vector whose first value is a symbol. -/
def toVal : Option Executable → RuntimeVal
  | none => .void
  | some .account => .vector [.symbol "Account".toUTF8]
  | some .stellarAsset => .vector [.symbol "StellarAsset".toUTF8]
  | some (.wasm hash) => .vector [.symbol "Wasm".toUTF8, .bytes (Int256Codec.u256_val_to_be_bytes hash)]

theorem lookup_account (accounts : Accounts) (ctx : ContractTtl.Context) (state : ContractTtl.State)
    (key : BitVec 256) (present : Bool) (checked : accounts key = .ok present) :
    lookup accounts ctx state (.account key) = .ok (if present then some .account else none) := by
  simp [lookup, checked, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem lookup_account_error (accounts : Accounts) (ctx : ContractTtl.Context)
    (state : ContractTtl.State) (key : BitVec 256) (error : Storage.Error)
    (failed : accounts key = .error error) :
    lookup accounts ctx state (.account key) = .error (.storage error) := by
  simp [lookup, failed, Except.mapError, Bind.bind, Except.bind]

theorem lookup_contract_missing (accounts : Accounts) (ctx : ContractTtl.Context)
    (state : ContractTtl.State) (id : ContractTtl.Hash)
    (access : Storage.enforce ctx (ContractTtl.slot (.instance id)) .readOnly = .ok ())
    (missing : state (ContractTtl.slot (.instance id)) = none) :
    lookup accounts ctx state (.contract id) = .ok none := by
  simp [lookup, access, Storage.valueAt, missing, Except.mapError,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem lookup_contract_executable (accounts : Accounts) (ctx : ContractTtl.Context)
    (state : ContractTtl.State) (id : ContractTtl.Hash) (executable : ContractTtl.Executable)
    (access : Storage.enforce ctx (ContractTtl.slot (.instance id)) .readOnly = .ok ())
    (found : Storage.valueAt state (ContractTtl.slot (.instance id)) = some (.instance executable)) :
    lookup accounts ctx state (.contract id) =
      match executable with
      | .wasm hash => .ok (some (.wasm hash))
      | .stellarAsset => .ok (some .stellarAsset)
      | .externalRef reference => (ContractTtl.resolveReference ctx state reference).map (some ∘ .wasm) := by
  cases executable with
  | wasm hash =>
    simp [lookup, access, found, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]
  | stellarAsset =>
    simp [lookup, access, found, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]
  | externalRef reference =>
    cases resolved : ContractTtl.resolveReference ctx state reference <;>
      simp [lookup, access, found, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure,
        Except.map, resolved]

theorem lookup_contract_access_error (accounts : Accounts) (ctx : ContractTtl.Context)
    (state : ContractTtl.State) (id : ContractTtl.Hash) (error : Storage.Error)
    (denied : Storage.enforce ctx (ContractTtl.slot (.instance id)) .readOnly = .error error) :
    lookup accounts ctx state (.contract id) = .error (.storage error) := by
  simp [lookup, denied, Except.mapError, Bind.bind, Except.bind]

theorem wasm_hash_size (hash : ContractTtl.Hash) :
    (Int256Codec.u256_val_to_be_bytes hash).size = 32 :=
  (Int256Codec.u256_val_to_be_bytes_spec hash).1

end SorobanLean.Host.AddressExecutable
