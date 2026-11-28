import NativeFrameRollback
import SorobanLean.ProofAudit

namespace NativeInvokeFrameEntry

inductive Address (ContractId : Type) where
  | contract (id : ContractId)
  | other

inductive Rejection where
  | addressType
  | reservedFunction
  | reentry

structure Call (ContractId Symbol Value : Type) where
  id : ContractId
  name : Symbol
  args : List Value

structure Decode (InputName InputArg Symbol Value HostError : Type) where
  name : InputName → Except HostError Symbol
  args : List InputArg → Except HostError (List Value)
  text : Symbol → Except HostError String
  reject : Rejection → HostError

/-- InvokeContract runs with external call parameters. The scan receives the
contract IDs of live frames, with `none` for a HostFunction frame. The native
scan runs innermost first, but this reentry mode rejects any match. -/
def externalCall [DecidableEq ContractId] (decode : Decode InputName InputArg Symbol Value HostError)
    (address : Address ContractId) (name : InputName) (args : List InputArg)
    (frames : List (Option ContractId)) : Except HostError (Call ContractId Symbol Value) := do
  let .contract id := address | throw (decode.reject .addressType)
  let symbol ← decode.name name
  let values ← decode.args args
  let text ← decode.text symbol
  if text.startsWith "__" then throw (decode.reject .reservedFunction)
  if some id ∈ frames then throw (decode.reject .reentry)
  return ⟨id, symbol, values⟩

theorem invalid_address_stops (decode : Decode InputName InputArg Symbol Value HostError)
    [DecidableEq ContractId] (name : InputName) (args : List InputArg) (frames : List (Option ContractId)) :
    externalCall decode .other name args frames = .error (decode.reject .addressType) := rfl

theorem reserved_name_stops [DecidableEq ContractId] (decode : Decode InputName InputArg Symbol Value HostError)
    (id : ContractId) (name : InputName) (args : List InputArg) (frames : List (Option ContractId))
    (symbol : Symbol) (values : List Value) (text : String)
    (named : decode.name name = .ok symbol) (decoded : decode.args args = .ok values)
    (rendered : decode.text symbol = .ok text) (reserved : text.startsWith "__" = true) :
    externalCall decode (.contract id) name args frames = .error (decode.reject .reservedFunction) := by
  simp [externalCall, named, decoded, rendered, reserved, Bind.bind, Except.bind, throw, throwThe,
    MonadExceptOf.throw]

theorem live_contract_stops [DecidableEq ContractId] (decode : Decode InputName InputArg Symbol Value HostError)
    (id : ContractId) (name : InputName) (args : List InputArg) (frames : List (Option ContractId))
    (symbol : Symbol) (values : List Value) (text : String)
    (named : decode.name name = .ok symbol) (decoded : decode.args args = .ok values)
    (rendered : decode.text symbol = .ok text) (ordinary : text.startsWith "__" = false)
    (present : some id ∈ frames) :
    externalCall decode (.contract id) name args frames = .error (decode.reject .reentry) := by
  simp [externalCall, named, decoded, rendered, ordinary, present, Bind.bind, Except.bind, throw,
    throwThe, MonadExceptOf.throw]

theorem outer_host_frame_admits [DecidableEq ContractId] (decode : Decode InputName InputArg Symbol Value HostError)
    (id : ContractId) (name : InputName) (args : List InputArg)
    (symbol : Symbol) (values : List Value) (text : String)
    (named : decode.name name = .ok symbol) (decoded : decode.args args = .ok values)
    (rendered : decode.text symbol = .ok text) (ordinary : text.startsWith "__" = false) :
    externalCall decode (.contract id) name args [none] = .ok ⟨id, symbol, values⟩ := by
  simp [externalCall, named, decoded, rendered, ordinary, Bind.bind, Except.bind, Pure.pure, Except.pure]

structure WasmOps (ContractId Vm Instance Hash HostError : Type) where
  resolve : ContractId → Except HostError (Instance × Hash)
  chargeCopy : Nat → Except HostError Unit
  callerMark : Except HostError (Option UInt64)
  instantiate : ContractId → Hash → Except HostError (Vm × Option UInt64)
  borrowCaller : Except HostError Unit

structure WasmEntry (Vm Instance Symbol Value Object : Type) where
  vm : Vm
  name : Symbol
  args : List Value
  contractInstance : Instance
  relativeObjects : List Object
  openingMemory : UInt64
  callerMemory : Option UInt64

/-- Reset the caller's top context to its old memory charge and transfer
the excess to the new VM context. An empty stack supplies zero initial charge. -/
def transferMemory (mark : UInt64) (after : Option UInt64) : UInt64 × Option UInt64 :=
  match after with
  | none => (0, none)
  | some current => (if current < mark then 0 else current - mark, some mark)

def prepareWasm (ops : WasmOps ContractId Vm Instance Hash HostError) (call : Call ContractId Symbol Value) :
    Except HostError (WasmEntry Vm Instance Symbol Value Object) := do
  let (contractInstance, hash) ← ops.resolve call.id
  ops.chargeCopy call.args.length
  let mark ← ops.callerMark
  let (vm, after) ← ops.instantiate call.id hash
  ops.borrowCaller
  let (openingMemory, callerMemory) := transferMemory (mark.getD 0) after
  return ⟨vm, call.name, call.args, contractInstance, [], openingMemory, callerMemory⟩

abbrev WithWasmFrame (Vm Instance Symbol Value Object HostError : Type) :=
  WasmEntry Vm Instance Symbol Value Object → (Unit → Except HostError Value) → Except HostError Value

def callWasm (ops : WasmOps ContractId Vm Instance Hash HostError) (call : Call ContractId Symbol Value)
    (withFrame : WithWasmFrame Vm Instance Symbol Value Object HostError)
    (raw : Vm → Symbol → List Value → Bool → Except HostError Value) : Except HostError Value := do
  let entry ← prepareWasm ops call
  withFrame entry (fun () => raw entry.vm entry.name entry.args false)

theorem direct_wasm_enters_frame (ops : WasmOps ContractId Vm Instance Hash HostError) (call : Call ContractId Symbol Value)
    (withFrame : WithWasmFrame Vm Instance Symbol Value Object HostError)
    (raw : Vm → Symbol → List Value → Bool → Except HostError Value)
    (contractInstance : Instance) (hash : Hash) (vm : Vm) (mark current : UInt64)
    (resolved : ops.resolve call.id = .ok (contractInstance, hash)) (charged : ops.chargeCopy call.args.length = .ok ())
    (readMark : ops.callerMark = .ok (some mark))
    (instantiated : ops.instantiate call.id hash = .ok (vm, some current))
    (borrowed : ops.borrowCaller = .ok ()) (monotone : mark ≤ current) :
    callWasm ops call withFrame raw =
      withFrame ⟨vm, call.name, call.args, contractInstance, [], current - mark, some mark⟩
        (fun () => raw vm call.name call.args false) := by
  simp [callWasm, prepareWasm, resolved, charged, readMark, instantiated, borrowed, transferMemory,
    UInt64.not_lt.mpr monotone, Bind.bind, Except.bind, Pure.pure, Except.pure]

inductive HostFrameKind where
  | invokeContract

abbrev WithHostFrame (Value HostError State : Type) :=
  HostFrameKind → (Unit → Except HostError Value) → Except HostError Value × State

/-- Return-value conversion is outside the outer HostFunction frame. -/
def invokeFunction (withFrame : WithHostFrame Value HostError State)
    (body : Unit → Except HostError Value) (encode : Value → Except HostError ScVal) :
    Except HostError ScVal × State :=
  let (reply, next) := withFrame .invokeContract body
  (reply >>= encode, next)

def invokeWasmContract [DecidableEq ContractId] (decode : Decode InputName InputArg Symbol Value HostError)
    (address : Address ContractId) (name : InputName) (args : List InputArg) (frames : List (Option ContractId))
    (ops : WasmOps ContractId Vm Instance Hash HostError)
    (outer : WithHostFrame Value HostError State) (inner : WithWasmFrame Vm Instance Symbol Value Object HostError)
    (raw : Vm → Symbol → List Value → Bool → Except HostError Value)
    (encode : Value → Except HostError ScVal) : Except HostError ScVal × State :=
  invokeFunction outer (fun () =>
    externalCall decode address name args frames >>= fun call => callWasm ops call inner raw) encode

theorem admitted_invoke_routes_raw [DecidableEq ContractId]
    (decode : Decode InputName InputArg Symbol Value HostError)
    (address : Address ContractId) (name : InputName) (args : List InputArg) (frames : List (Option ContractId))
    (ops : WasmOps ContractId Vm Instance Hash HostError)
    (outer : WithHostFrame Value HostError State) (inner : WithWasmFrame Vm Instance Symbol Value Object HostError)
    (raw : Vm → Symbol → List Value → Bool → Except HostError Value)
    (encode : Value → Except HostError ScVal) (call : Call ContractId Symbol Value)
    (entry : WasmEntry Vm Instance Symbol Value Object)
    (admitted : externalCall decode address name args frames = .ok call)
    (prepared : prepareWasm ops call = .ok entry) :
    invokeWasmContract decode address name args frames ops outer inner raw encode =
      invokeFunction outer (fun () => inner entry (fun () => raw entry.vm entry.name entry.args false)) encode := by
  simp [invokeWasmContract, callWasm, admitted, prepared, Bind.bind, Except.bind]

theorem outer_frame_error_skips_encode (withFrame : WithHostFrame Value HostError State)
    (body : Unit → Except HostError Value) (encode : Value → Except HostError ScVal)
    (error : HostError) (next : State) (rejected : withFrame .invokeContract body = (.error error, next)) :
    invokeFunction withFrame body encode = (.error error, next) := by
  simp [invokeFunction, rejected, Bind.bind, Except.bind]

open NativeFrameRollback (Savepoint Cleanup returnedError)

def finishOuterFrame
    (savepoint : Savepoint StorageMap AuthSnapshot)
    (dirty : NativeFrameRollback.State StorageMap Footprint Event Auth Frame)
    (cleanup : Cleanup StorageMap Footprint Event Auth Frame AuthSnapshot HostError)
    (success : Value → Except HostError Value × NativeFrameRollback.State StorageMap Footprint Event Auth Frame) :
    WithHostFrame Value HostError (NativeFrameRollback.State StorageMap Footprint Event Auth Frame) :=
  fun _ body => match body () with
    | .ok value => success value
    | .error error =>
      let (finalError, next) := returnedError error savepoint dirty cleanup
      (.error finalError, next)

/-- Connect an already-admitted HostFunction frame to the reviewed rollback
projection when the InvokeContract body rejects its supplied address. -/
theorem invalid_address_routes_to_rollback [DecidableEq ContractId]
    (decode : Decode InputName InputArg Symbol Value HostError)
    (name : InputName) (args : List InputArg) (frames : List (Option ContractId))
    (call : Call ContractId Symbol Value → Except HostError Value) (encode : Value → Except HostError ScVal)
    (savepoint : Savepoint StorageMap AuthSnapshot)
    (dirty : NativeFrameRollback.State StorageMap Footprint Event Auth Frame)
    (cleanup : Cleanup StorageMap Footprint Event Auth Frame AuthSnapshot HostError)
    (success : Value → Except HostError Value × NativeFrameRollback.State StorageMap Footprint Event Auth Frame) :
    invokeFunction (finishOuterFrame savepoint dirty cleanup success)
      (fun () => externalCall decode .other name args frames >>= call) encode =
      let (finalError, next) := returnedError (decode.reject .addressType) savepoint dirty cleanup
      (.error finalError, next) := by
  simp only [invalid_address_stops, Bind.bind, Except.bind, invokeFunction, finishOuterFrame]

/-- An error returned by the already-finished Wasm frame reaches rollback of
the enclosing HostFunction frame before any return-value conversion. -/
theorem wasm_error_routes_to_outer_rollback [DecidableEq ContractId]
    (decode : Decode InputName InputArg Symbol Value HostError)
    (address : Address ContractId) (name : InputName) (args : List InputArg) (frames : List (Option ContractId))
    (ops : WasmOps ContractId Vm Instance Hash HostError)
    (inner : WithWasmFrame Vm Instance Symbol Value Object HostError)
    (raw : Vm → Symbol → List Value → Bool → Except HostError Value)
    (encode : Value → Except HostError ScVal) (call : Call ContractId Symbol Value)
    (entry : WasmEntry Vm Instance Symbol Value Object) (error : HostError)
    (savepoint : Savepoint StorageMap AuthSnapshot)
    (dirty : NativeFrameRollback.State StorageMap Footprint Event Auth Frame)
    (cleanup : Cleanup StorageMap Footprint Event Auth Frame AuthSnapshot HostError)
    (success : Value → Except HostError Value × NativeFrameRollback.State StorageMap Footprint Event Auth Frame)
    (admitted : externalCall decode address name args frames = .ok call)
    (prepared : prepareWasm ops call = .ok entry)
    (rejected : inner entry (fun () => raw entry.vm entry.name entry.args false) = .error error) :
    invokeWasmContract decode address name args frames ops (finishOuterFrame savepoint dirty cleanup success)
      inner raw encode =
      let (finalError, next) := returnedError error savepoint dirty cleanup
      (.error finalError, next) := by
  rw [admitted_invoke_routes_raw decode address name args frames ops _ inner raw encode call entry admitted prepared]
  simp only [invokeFunction, finishOuterFrame, rejected, Bind.bind, Except.bind]

end NativeInvokeFrameEntry

#audit_soroban_theorem NativeInvokeFrameEntry.invalid_address_stops
#audit_soroban_theorem NativeInvokeFrameEntry.reserved_name_stops
#audit_soroban_theorem NativeInvokeFrameEntry.live_contract_stops
#audit_soroban_theorem NativeInvokeFrameEntry.outer_host_frame_admits
#audit_soroban_theorem NativeInvokeFrameEntry.direct_wasm_enters_frame
#audit_soroban_theorem NativeInvokeFrameEntry.admitted_invoke_routes_raw
#audit_soroban_theorem NativeInvokeFrameEntry.outer_frame_error_skips_encode
#audit_soroban_theorem NativeInvokeFrameEntry.invalid_address_routes_to_rollback
#audit_soroban_theorem NativeInvokeFrameEntry.wasm_error_routes_to_outer_rollback
