import Aeneas
import SorobanLean.Host.StellarAsset
import SorobanLean.Host.ValueOrder
import SorobanLean.SDK.Int256
import SorobanLean.SDK.Map

/-! # Canonical External Types for Aeneas-Extracted Soroban Contracts

Provides the shared Aeneas type bindings backed directly by `SorobanLean`,
eliminating per-crate / per-client re-implementations of `I256`, `U256`,
`Address`, `MuxedAddress`, `Bytes`, `Vec`, `Map`, `Timepoint`, `Duration`,
`Env`, `Storage`, `Events`, and `TokenClient`, together with clean embedding
and invariant bridges to `Host.Math.Word`, `SDK.Int256`, `SDK.Vector`, and
`Host.MapModel`.
-/

namespace SorobanLeanAeneas

open Aeneas Aeneas.Std
open SorobanLean.Host

/-- 256-bit signed integer (`soroban_sdk::I256`) backed by mathematical `Int` with
host 256-bit range traps proved equivalent to `SorobanLean.Host.Math.Word`. -/
abbrev I256 : Type := Int

/-- 256-bit unsigned integer (`soroban_sdk::U256`) backed by mathematical `Nat` with
host 256-bit range traps proved equivalent to `SorobanLean.Host.Math.Word`. -/
abbrev U256 : Type := Nat

/-- Contract or account address (`soroban_sdk::Address`). -/
abbrev Address : Type := StellarAsset.Address

/-- Multiplexed address (`soroban_sdk::MuxedAddress`), pairing an `Address` with
an optional 64-bit multiplexing identifier. -/
structure MuxedAddress where
  address : Address
  id : Option UInt64 := none
  deriving DecidableEq

/-- Opaque host byte buffer (`soroban_sdk::Bytes`). -/
abbrev Bytes : Type := ByteArray

/-- Fixed-width byte array (`soroban_sdk::BytesN<N>`). -/
abbrev BytesN (N : Nat) : Type := SorobanLean.SDK.BytesN N

/-- Host-managed growable vector (`soroban_sdk::Vec<T>`). -/
abbrev Vec (T : Type) : Type := List T

/-- Host-managed ordered association map (`soroban_sdk::Map<K, V>`). -/
abbrev Map (K V : Type) : Type := List (K × V)

/-- 64-bit Unix timestamp (`soroban_sdk::Timepoint`). -/
abbrev Timepoint : Type := UInt64

/-- 64-bit duration in seconds (`soroban_sdk::Duration`). -/
abbrev Duration : Type := UInt64

/-- Contract error (`soroban_sdk::Error`). -/
abbrev ContractError : Type := UInt32

/-- Value-decoding failure (`soroban_sdk::ConversionError`). -/
inductive ConversionError where
  | conversionError
  deriving DecidableEq, Repr

/-- Recoverable cross-contract invocation error (`soroban_sdk::InvokeError`). -/
inductive InvokeError where
  | abort
  | contract (code : UInt32)
  deriving DecidableEq, Repr

/-- Stateful Soroban environment (`&mut Env` / `&mut impl SorobanHost`)
backed directly by `SorobanLean.Host.LedgerState.State` and its `Context`. -/
structure EnvState where
  ctx : LedgerState.Context
  state : LedgerState.State

/-- Storage handle (`soroban_sdk::storage::Storage`). -/
abbrev StorageHandle : Type := LedgerState.StorageContext

/-- Instance/persistent/temporary storage bucket handle. -/
structure StorageBucket where
  durability : Storage.Durability
  ctx : LedgerState.StorageContext

/-- Token client (`soroban_sdk::token::Client` / `ClientMut`) bound to a token contract address. -/
structure TokenClient where
  token : Auth.ContractId

/-! ## Connections to `SorobanLean` Host & SDK Models -/

namespace MuxedAddress

def ofAddress (addr : Address) : MuxedAddress := ⟨addr, none⟩

def toRuntimeVal (m : MuxedAddress) : RuntimeVal :=
  match m.address, m.id with
  | .account id, none => .address id
  | .contract id, none => .contractAddress id
  | .account id, some mux => .muxedAccount id mux.toBitVec
  | .contract id, some mux => .muxedContract id mux.toBitVec

theorem recipient_roundtrip (m : MuxedAddress) :
    StellarAsset.recipient m.toRuntimeVal = .ok (m.address, m.id.map UInt64.toBitVec) := by
  rcases m with ⟨addr, id⟩
  cases addr <;> cases id <;> rfl

end MuxedAddress

namespace InvokeError

def ofHostError (err : HostError) : InvokeError :=
  match HostError.recoveryCode err with
  | some sc => if sc.kind = 0 then .contract sc.code else .abort
  | none => .abort

theorem ofHostError_contractError (code : UInt32) :
    ofHostError (.contractError code) = .contract code := rfl

theorem ofHostError_nonRecoverable {err : HostError} (h : HostError.recoveryCode err = none) :
    ofHostError err = .abort := by
  simp [ofHostError, h]

end InvokeError

namespace I256

def MIN : Int := Math.minI256
def MAX : Int := Math.maxI256Exclusive - 1

def InRange (v : I256) : Prop :=
  Math.minI256 ≤ v ∧ v < Math.maxI256Exclusive

theorem inRange_iff (v : I256) : InRange v ↔ MIN ≤ v ∧ v ≤ MAX := by
  simp only [InRange, MIN, MAX, Math.minI256, Math.maxI256Exclusive, Int.le_sub_one_iff]

def toWord (v : I256) : Math.Word := BitVec.ofInt 256 v
def ofWord (w : Math.Word) : I256 := w.toInt

theorem ofWord_inRange (w : Math.Word) : InRange (ofWord w) :=
  ⟨BitVec.le_toInt w, BitVec.toInt_lt⟩

theorem ofWord_toWord {v : I256} (h : InRange v) : ofWord (toWord v) = v :=
  Math.i256_ofInt_toInt h

theorem toWord_ofWord (w : Math.Word) : toWord (ofWord w) = w :=
  BitVec.eq_of_toInt_eq (Math.i256_ofInt_toInt (ofWord_inRange w))

theorem toWord_from_i128 (i : BitVec 128) :
    (SorobanLean.SDK.Int256.I256.from_i128 i).toInt = i.toInt :=
  SorobanLean.SDK.Int256.I256.from_i128_spec i

end I256

namespace U256

def MAX : Nat := 2^256 - 1

def InRange (v : U256) : Prop := v < 2^256

theorem inRange_iff (v : U256) : InRange v ↔ v ≤ MAX := by
  simpa [InRange, MAX] using (Nat.le_sub_one_iff_lt (by decide : 0 < 2^256)).symm

def toWord (v : U256) : Math.Word := BitVec.ofNat 256 v
def ofWord (w : Math.Word) : U256 := w.toNat

theorem ofWord_inRange (w : Math.Word) : InRange (ofWord w) := w.isLt

theorem ofWord_toWord {v : U256} (h : InRange v) : ofWord (toWord v) = v :=
  Math.u256_ofNat_toNat h

theorem toWord_ofWord (w : Math.Word) : toWord (ofWord w) = w :=
  BitVec.eq_of_toNat_eq (Math.u256_ofNat_toNat (ofWord_inRange w))

theorem toWord_from_u128 (u : BitVec 128) :
    (SorobanLean.SDK.Int256.U256.from_u128 u).toNat = u.toNat :=
  SorobanLean.SDK.Int256.U256.from_u128_spec u

end U256

namespace Vec

abbrev Valid {T : Type} (v : Vec T) : Prop := v.length < 2^32

def toRuntimeVals {T : Type} (encode : T → RuntimeVal) (v : Vec T) : RuntimeVal :=
  .vector (v.map encode)

theorem sdk_try_from_val {T : Type} (encode : T → RuntimeVal) (v : Vec T) :
    SorobanLean.SDK.Vector.try_from_val (toRuntimeVals encode v) = .ok (v.map encode) := rfl

theorem sdk_len_of_valid {T : Type} {v : Vec T} (h : Valid v) :
    SorobanLean.SDK.Vector.len v = .ok (UInt32.ofNat v.length) :=
  SorobanLean.SDK.Vector.len_of_valid v h

end Vec

namespace Map

def Valid {K V ε : Type} (cmp : MapModel.KeyCompare K ε) (m : Map K V) : Prop :=
  m.length < 2^32 ∧ MapModel.AdjacentSorted cmp m

theorem fromSorted_iff_valid {K V ε : Type} (cmp : MapModel.KeyCompare K ε) (m : Map K V) :
    MapModel.fromSorted cmp m = .ok m ↔ Valid cmp m := by
  rw [MapModel.from_sorted_spec]
  simp [Valid]

theorem valid_keys_nodup {K V ε : Type} {cmp : MapModel.KeyCompare K ε} {m : Map K V}
    (transitive : ∀ a b c, cmp a b = .ok .lt → cmp b c = .ok .lt → cmp a c = .ok .lt)
    (reflexive : ∀ k, cmp k k = .ok .eq)
    (h : Valid cmp m) : (MapModel.keys m).Nodup :=
  MapModel.ordered_keys_distinct (MapModel.adjacent_sorted_pairwise transitive m h.2) reflexive

def runtimeCompare (a b : RuntimeVal) : Except Empty Ordering :=
  .ok (ValueOrder.compareValues a b)

def ValidRuntime (m : Map RuntimeVal RuntimeVal) : Prop :=
  Valid runtimeCompare m

theorem sdk_try_from_val (m : Map RuntimeVal RuntimeVal) :
    SorobanLean.SDK.Map.try_from_val (.map m) = .ok m := rfl

end Map

end SorobanLeanAeneas
