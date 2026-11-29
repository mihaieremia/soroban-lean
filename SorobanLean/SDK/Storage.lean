import SorobanLean.Host.Storage
import SorobanLean.SDK.Ledger

namespace SorobanLean.SDK.Storage

open SorobanLean.Host.Storage (Context Durability State)

structure Codec (Key StorageKey Value StorageValue DecodeError : Type) where
  encodeKey : Key → StorageKey
  encodeValue : Value → StorageValue
  decodeValue : StorageValue → Except DecodeError Value

inductive Error (DecodeError : Type) where
  | host (error : Host.Storage.Error)
  | conversion (error : DecodeError)
  deriving DecidableEq, Repr

variable {ContractId Key StorageKey Value StorageValue DecodeError : Type}

def has (ctx : Context ContractId StorageKey) (state : State ContractId StorageKey StorageValue)
    (durability : Durability) (codec : Codec Key StorageKey Value StorageValue DecodeError)
    (key : Key) : Except Host.Storage.Error Bool :=
  Host.Storage.hasContractData ctx state durability (codec.encodeKey key)

theorem has_spec (ctx : Context ContractId StorageKey) (state : State ContractId StorageKey StorageValue)
    (durability : Durability) (codec : Codec Key StorageKey Value StorageValue DecodeError)
    (key : Key) :
    has ctx state durability codec key =
      Host.Storage.hasContractData ctx state durability (codec.encodeKey key) := rfl

/--
The SDK checks presence before loading and decoding the value. The model
represents a host failure or a failing typed conversion as an error.
-/
def get (ctx : Context ContractId StorageKey) (state : State ContractId StorageKey StorageValue)
    (durability : Durability) (codec : Codec Key StorageKey Value StorageValue DecodeError)
    (key : Key) : Except (Error DecodeError) (Option Value) :=
  match has ctx state durability codec key with
  | .error error => .error (.host error)
  | .ok false => .ok none
  | .ok true =>
    match Host.Storage.getContractData ctx state durability (codec.encodeKey key) with
    | .error error => .error (.host error)
    | .ok raw => ((codec.decodeValue raw).map some).mapError Error.conversion

def set [DecidableEq ContractId] [DecidableEq StorageKey] (ctx : Context ContractId StorageKey)
    (state : State ContractId StorageKey StorageValue) (durability : Durability)
    (codec : Codec Key StorageKey Value StorageValue DecodeError) (key : Key) (value : Value) :
    Except Host.Storage.Error (State ContractId StorageKey StorageValue) :=
  Host.Storage.putContractData ctx state durability (codec.encodeKey key) (codec.encodeValue value)

theorem set_spec [DecidableEq ContractId] [DecidableEq StorageKey]
    (ctx : Context ContractId StorageKey) (state : State ContractId StorageKey StorageValue)
    (durability : Durability) (codec : Codec Key StorageKey Value StorageValue DecodeError)
    (key : Key) (value : Value) :
    set ctx state durability codec key value =
      Host.Storage.putContractData ctx state durability (codec.encodeKey key) (codec.encodeValue value) := rfl

def remove [DecidableEq ContractId] [DecidableEq StorageKey] (ctx : Context ContractId StorageKey)
    (state : State ContractId StorageKey StorageValue) (durability : Durability)
    (codec : Codec Key StorageKey Value StorageValue DecodeError) (key : Key) :
    Except Host.Storage.Error (State ContractId StorageKey StorageValue) :=
  Host.Storage.delContractData ctx state durability (codec.encodeKey key)

theorem remove_spec [DecidableEq ContractId] [DecidableEq StorageKey]
    (ctx : Context ContractId StorageKey) (state : State ContractId StorageKey StorageValue)
    (durability : Durability) (codec : Codec Key StorageKey Value StorageValue DecodeError)
    (key : Key) :
    remove ctx state durability codec key =
      Host.Storage.delContractData ctx state durability (codec.encodeKey key) := rfl

def extendKeyTtl [DecidableEq ContractId] [DecidableEq StorageKey]
    (ctx : Context ContractId StorageKey) (state : State ContractId StorageKey StorageValue)
    (time : Host.Storage.LedgerTime) (durability : Durability)
    (codec : Codec Key StorageKey Value StorageValue DecodeError)
    (key : Key) (threshold extendTo : UInt32) :
    Except Host.Storage.Error (State ContractId StorageKey StorageValue) :=
  Host.Storage.extendContractDataTtl ctx state time durability (codec.encodeKey key)
    threshold extendTo

def extendPersistentTtlWithLimits [DecidableEq ContractId] [DecidableEq StorageKey]
    (ctx : Context ContractId StorageKey) (state : State ContractId StorageKey StorageValue)
    (time : Host.Storage.LedgerTime) (codec : Codec Key StorageKey Value StorageValue DecodeError)
    (key : Key) (extendTo minExtension maxExtension : UInt32) :
    Except Host.Storage.Error (State ContractId StorageKey StorageValue) :=
  Host.Storage.extendContractDataTtlV2 ctx state time .persistent (codec.encodeKey key)
    extendTo minExtension maxExtension

/-- The common `try_update` helper in soroban-sdk 29.0.1 (`src/storage.rs`).
The typed read precedes the callback. Its error is an ordinary Rust result,
while host and conversion failures stop execution. The callback is an `Except`
value of type `Option Value → Except UpdateError Value`: it has no host-state
parameter. `try_update_pure_callback` records that the store changes only
when the subsequent `set` succeeds. -/
def tryUpdate [DecidableEq ContractId] [DecidableEq StorageKey] {UpdateError : Type}
    (ctx : Context ContractId StorageKey) (state : State ContractId StorageKey StorageValue)
    (durability : Durability) (codec : Codec Key StorageKey Value StorageValue DecodeError)
    (key : Key) (callback : Option Value → Except UpdateError Value) :
    Except (Error DecodeError) (Except UpdateError Value × State ContractId StorageKey StorageValue) :=
  match get ctx state durability codec key with
  | .error error => .error error
  | .ok value =>
    match callback value with
    | .error error => .ok (.error error, state)
    | .ok updated =>
      match set ctx state durability codec key updated with
      | .error error => .error (.host error)
      | .ok next => .ok (.ok updated, next)

theorem try_update_callback_error [DecidableEq ContractId] [DecidableEq StorageKey]
    {UpdateError : Type} (ctx : Context ContractId StorageKey)
    (state : State ContractId StorageKey StorageValue) (durability : Durability)
    (codec : Codec Key StorageKey Value StorageValue DecodeError) (key : Key)
    (callback : Option Value → Except UpdateError Value) (value : Option Value) (error : UpdateError)
    (hget : get ctx state durability codec key = .ok value) (hcallback : callback value = .error error) :
    tryUpdate ctx state durability codec key callback = .ok (.error error, state) := by
  simp [tryUpdate, hget, hcallback]

/-- The total callback of the SDK's `update` follows the successful
callback path of `try_update`. -/
def update [DecidableEq ContractId] [DecidableEq StorageKey]
    (ctx : Context ContractId StorageKey) (state : State ContractId StorageKey StorageValue)
    (durability : Durability) (codec : Codec Key StorageKey Value StorageValue DecodeError)
    (key : Key) (callback : Option Value → Value) :
    Except (Error DecodeError) (Value × State ContractId StorageKey StorageValue) :=
  (tryUpdate (UpdateError := Empty) ctx state durability codec key (.ok ∘ callback)).map
    fun (result, next) =>
      match result with
      | .ok value => (value, next)
      | .error impossible => nomatch impossible

section UpdateLaws

variable [DecidableEq ContractId] [DecidableEq StorageKey] {UpdateError : Type}
variable {ctx : Context ContractId StorageKey} {state next : State ContractId StorageKey StorageValue}
variable {durability : Durability} {codec : Codec Key StorageKey Value StorageValue DecodeError}
variable {key : Key} {callback : Option Value → Except UpdateError Value} {updated : Value}

/-- The callback is `Option Value → Except UpdateError Value`. It has no
host-state parameter, so a returned store is the input store unless the
subsequent `set` succeeds. -/
theorem try_update_pure_callback :
    match tryUpdate ctx state durability codec key callback with
    | .error _ => True
    | .ok (.error _, next) => next = state
    | .ok (.ok updated, next) =>
        set ctx state durability codec key updated = .ok next := by
  cases read : get ctx state durability codec key with
  | error _ => simp [tryUpdate, read]
  | ok prior =>
    cases transformed : callback prior with
    | error _ => simp [tryUpdate, read, transformed]
    | ok value =>
      cases written : set ctx state durability codec key value with
      | error _ => simp [tryUpdate, read, transformed, written]
      | ok next =>
        simp [tryUpdate, read, transformed, written]

/-- A successful update reads, transforms, and writes the same encoded key. -/
theorem try_update_success_iff :
    tryUpdate ctx state durability codec key callback = .ok (.ok updated, next) ↔
      ∃ prior, get ctx state durability codec key = .ok prior ∧
        callback prior = .ok updated ∧ set ctx state durability codec key updated = .ok next := by
  cases read : get ctx state durability codec key with
  | error error => simp [tryUpdate, read]
  | ok prior =>
    cases transformed : callback prior with
    | error error => simp [tryUpdate, read, transformed]
    | ok value =>
      by_cases same : value = updated
      · subst updated
        cases written : set ctx state durability codec key value <;>
          simp [tryUpdate, read, transformed, written]
      · cases written : set ctx state durability codec key value <;>
          simp [tryUpdate, read, transformed, written, same]

/-- A callback error occurs only after reading the old value. It returns the
    original storage state because the wrapper has yet to call `set`. -/
theorem try_update_callback_error_iff {error : UpdateError} :
    tryUpdate ctx state durability codec key callback = .ok (.error error, next) ↔
      next = state ∧ ∃ prior, get ctx state durability codec key = .ok prior ∧
        callback prior = .error error := by
  cases read : get ctx state durability codec key with
  | error failure => simp [tryUpdate, read]
  | ok prior =>
    cases transformed : callback prior with
    | error failure =>
      simp [tryUpdate, read, transformed, eq_comm, and_comm]
    | ok value =>
      cases written : set ctx state durability codec key value <;>
        simp [tryUpdate, read, transformed, written]

/-- A read failure stops before the callback. A write failure requires
    a successful read and callback, and `set` returns no new state. -/
theorem try_update_failure_iff {error : Error DecodeError} :
    tryUpdate ctx state durability codec key callback = .error error ↔
      get ctx state durability codec key = .error error ∨
        ∃ prior value failure, get ctx state durability codec key = .ok prior ∧
          callback prior = .ok value ∧ set ctx state durability codec key value = .error failure ∧
          error = .host failure := by
  cases read : get ctx state durability codec key with
  | error failure => simp [tryUpdate, read]
  | ok prior =>
    cases transformed : callback prior with
    | error failure => simp [tryUpdate, read, transformed]
    | ok value =>
      cases written : set ctx state durability codec key value <;>
        simp [tryUpdate, read, transformed, written, eq_comm]

theorem update_success_iff {transform : Option Value → Value} :
    update ctx state durability codec key transform = .ok (updated, next) ↔
      ∃ prior, get ctx state durability codec key = .ok prior ∧
        transform prior = updated ∧ set ctx state durability codec key updated = .ok next := by
  cases read : get ctx state durability codec key with
  | error error => simp [update, tryUpdate, read, Except.map]
  | ok prior =>
    by_cases same : transform prior = updated
    · subst updated
      cases written : set ctx state durability codec key (transform prior) <;>
        simp [update, tryUpdate, read, written, Except.map]
    · cases written : set ctx state durability codec key (transform prior) <;>
        simp [update, tryUpdate, read, written, Except.map, same]

/-- The successful write replaces one value, preserving the TTL of an
    existing entry or applying the durability's initial TTL on insertion. -/
theorem try_update_effect
    (success : tryUpdate ctx state durability codec key callback = .ok (.ok updated, next)) :
    let slot := ctx.slot durability (codec.encodeKey key)
    Host.Storage.valueAt next slot = some (codec.encodeValue updated) ∧
      Host.Storage.ttlAt next slot =
        (state slot).elim (ctx.ttlForNewEntry durability) Host.Storage.Entry.liveUntilLedger ∧
      ∀ other, other ≠ slot → next other = state other := by
  obtain ⟨_, _, _, written⟩ := try_update_success_iff.mp success
  exact Host.Storage.put_contract_data_effect ctx state next durability
    (codec.encodeKey key) (codec.encodeValue updated) written

theorem update_effect {transform : Option Value → Value}
    (success : update ctx state durability codec key transform = .ok (updated, next)) :
    let slot := ctx.slot durability (codec.encodeKey key)
    Host.Storage.valueAt next slot = some (codec.encodeValue updated) ∧
      Host.Storage.ttlAt next slot =
        (state slot).elim (ctx.ttlForNewEntry durability) Host.Storage.Entry.liveUntilLedger ∧
      ∀ other, other ≠ slot → next other = state other := by
  obtain ⟨_, _, _, written⟩ := update_success_iff.mp success
  exact Host.Storage.put_contract_data_effect ctx state next durability
    (codec.encodeKey key) (codec.encodeValue updated) written

end UpdateLaws

theorem get_spec (ctx : Context ContractId StorageKey)
    (state : State ContractId StorageKey StorageValue) (durability : Durability)
    (codec : Codec Key StorageKey Value StorageValue DecodeError) (key : Key) :
    let slot := ctx.slot durability (codec.encodeKey key)
    get ctx state durability codec key =
      match Host.Storage.enforce ctx slot .readOnly with
      | .error error => .error (.host error)
      | .ok () =>
        match Host.Storage.valueAt state slot with
        | none => .ok none
        | some value => ((codec.decodeValue value).map some).mapError Error.conversion := by
  cases haccess : Host.Storage.enforce ctx (ctx.slot durability (codec.encodeKey key)) .readOnly with
  | error error =>
    simp [get, has, Host.Storage.has_contract_data_spec, haccess, Except.map]
  | ok success =>
    cases success
    cases hvalue : Host.Storage.valueAt state (ctx.slot durability (codec.encodeKey key)) with
    | none =>
      simp [get, has, Host.Storage.has_contract_data_spec, haccess, hvalue,
        Except.map]
    | some value =>
      simp [get, has, Host.Storage.has_contract_data_spec, Host.Storage.get_contract_data_spec,
        haccess, hvalue, Except.map]

theorem get_after_set [DecidableEq ContractId] [DecidableEq StorageKey]
    (ctx : Context ContractId StorageKey) (state next : State ContractId StorageKey StorageValue)
    (durability : Durability) (codec : Codec Key StorageKey Value StorageValue DecodeError)
    (key : Key) (value : Value) (hset : set ctx state durability codec key value = .ok next)
    (hcodec : codec.decodeValue (codec.encodeValue value) = .ok value) :
    get ctx next durability codec key = .ok (some value) := by
  have hwrite := Host.Storage.write_access_of_put_contract_data_ok
    ctx state next durability (codec.encodeKey key) (codec.encodeValue value) hset
  have hread := Host.Storage.enforce_read_of_write ctx _ hwrite
  have hvalue := (Host.Storage.put_contract_data_effect
    ctx state next durability (codec.encodeKey key) (codec.encodeValue value) hset).1
  simp [get_spec, hread, hvalue, hcodec, Except.map, Except.mapError]

theorem get_after_remove [DecidableEq ContractId] [DecidableEq StorageKey]
    (ctx : Context ContractId StorageKey) (state next : State ContractId StorageKey StorageValue)
    (durability : Durability) (codec : Codec Key StorageKey Value StorageValue DecodeError)
    (key : Key) (hremove : remove ctx state durability codec key = .ok next) :
    get ctx next durability codec key = .ok none := by
  have hwrite := Host.Storage.write_access_of_del_contract_data_ok
    ctx state next durability (codec.encodeKey key) hremove
  have hread := Host.Storage.enforce_read_of_write ctx _ hwrite
  have hentry := (Host.Storage.del_contract_data_effect
    ctx state next durability (codec.encodeKey key) hremove).1
  rw [get_spec, hread]
  simp [Host.Storage.valueAt, hentry]

end SorobanLean.SDK.Storage
