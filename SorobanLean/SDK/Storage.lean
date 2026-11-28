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

def remove [DecidableEq ContractId] [DecidableEq StorageKey] (ctx : Context ContractId StorageKey)
    (state : State ContractId StorageKey StorageValue) (durability : Durability)
    (codec : Codec Key StorageKey Value StorageValue DecodeError) (key : Key) :
    Except Host.Storage.Error (State ContractId StorageKey StorageValue) :=
  Host.Storage.delContractData ctx state durability (codec.encodeKey key)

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

/-- Model of `try_update` for callbacks that have no host side effects. -/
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
