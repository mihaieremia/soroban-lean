import SorobanLean.Host.Auth
import SorobanLean.Host.ContractCreation

namespace SorobanLean.Host.InvokerAuth

structure Tracker where
  grantor : Auth.ContractId
  invocation : Auth.Tracker RuntimeVal

abbrev TrackerSet := List Tracker

def Tracker.start (grantor : Auth.ContractId) (tree : Auth.Tree RuntimeVal) : Tracker :=
  ⟨grantor, { root := tree }⟩

def Tracker.push (tracker : Tracker) (frame : Auth.Invocation RuntimeVal) : Tracker :=
  { tracker with invocation := tracker.invocation.push frame }

def Tracker.pop (tracker : Tracker) : Tracker :=
  { tracker with invocation := tracker.invocation.pop }

def Tracker.pending (tracker : Tracker) : Bool := tracker.invocation.frames.isEmpty

/-- Native frame exit drops trailing trackers that have completed their scope. -/
def expire (trackers : TrackerSet) : TrackerSet :=
  ((trackers.reverse).dropWhile Tracker.pending).reverse

def pushTrackers (trackers : TrackerSet) (invocation : Auth.Invocation RuntimeVal) : TrackerSet :=
  trackers.map (·.push invocation)

def popTrackers (trackers : TrackerSet) : TrackerSet :=
  expire (trackers.map Tracker.pop)

def addGrants (frames : List (Auth.Invocation RuntimeVal)) (trackers : TrackerSet)
    (trees : List (Auth.Tree RuntimeVal)) : Option TrackerSet :=
  match frames with
  | [] => none
  | current :: _ => some (trackers ++ trees.map (Tracker.start current.contract))

/-- Match an invoker tracker. When `current` is `none` (e.g. a `CreateContractHostFn`
    frame), no invoker tracker is skipped; when `some c`, `c`'s own trackers are skipped. -/
def Tracker.tryMatch (tracker : Tracker) (current : Option Auth.ContractId)
    (who : Auth.ContractId) (args : Auth.Args RuntimeVal) : Option (Auth.Path × Tracker) :=
  if tracker.grantor = who ∧ current ≠ some tracker.grantor then
    (tracker.invocation.extendMatch true args).map fun (path, next) =>
      (path, { tracker with invocation := next })
  else none

def consumeFirst (current : Option Auth.ContractId) (who : Auth.ContractId)
    (args : Auth.Args RuntimeVal) : TrackerSet → Option TrackerSet :=
  Auth.consumeFirst (·.tryMatch current who args)

def tryAuthorize (frames : List (Auth.Invocation RuntimeVal)) (trackers : TrackerSet)
    (who : Auth.ContractId) (args : Auth.Args RuntimeVal) : Option TrackerSet :=
  match frames with
  | current :: invoker :: _ =>
    if invoker.isContractCall && invoker.contract == who then some trackers
    else consumeFirst current.contractFrame? who args trackers
  | _ => none

@[simp] theorem Tracker.pop_push (tracker : Tracker) (frame : Auth.Invocation RuntimeVal) :
    (tracker.push frame).pop = tracker := by cases tracker; rfl

theorem popTrackers_pushTrackers (trackers : TrackerSet) (invocation : Auth.Invocation RuntimeVal) :
    popTrackers (pushTrackers trackers invocation) = expire trackers := by
  simp [popTrackers, pushTrackers, List.map_map, Function.comp_def]

theorem expire_single_pending (grantor : Auth.ContractId) (tree : Auth.Tree RuntimeVal) :
    expire [Tracker.start grantor tree] = [] := rfl

theorem expire_append_pending (trackers pending : TrackerSet)
    (allPending : ∀ tracker ∈ pending, Tracker.pending tracker) :
    expire (trackers ++ pending) = expire trackers := by
  have h : ∀ t ∈ pending.reverse, Tracker.pending t := by simpa using allPending
  simp [expire, List.reverse_append, List.dropWhile_append_of_pos h]

theorem Tracker.self_grant_cannot_match (tracker : Tracker) (args : Auth.Args RuntimeVal) :
    tracker.tryMatch (some tracker.grantor) tracker.grantor args = none := by
  simp [Tracker.tryMatch]

theorem Tracker.none_current_can_match (tracker : Tracker) (who : Auth.ContractId)
    (args : Auth.Args RuntimeVal) (path : Auth.Path) (next : Auth.Tracker RuntimeVal)
    (grantorEq : tracker.grantor = who)
    (matched : tracker.invocation.extendMatch true args = some (path, next)) :
    tracker.tryMatch none who args = some (path, { tracker with invocation := next }) := by
  simp [Tracker.tryMatch, grantorEq, matched]

theorem Tracker.match_consumes {tracker next : Tracker} {current : Option Auth.ContractId}
    {who : Auth.ContractId} {args : Auth.Args RuntimeVal} {path : Auth.Path}
    (matched : tracker.tryMatch current who args = some (path, next)) :
    tracker.grantor = who ∧ current ≠ some tracker.grantor ∧ next.grantor = who ∧
      path ∉ tracker.invocation.consumed ∧ path ∈ next.invocation.consumed ∧
      ∃ frame parents node, tracker.invocation.frames = ⟨frame, none⟩ :: parents ∧
        tracker.invocation.root.lookup path = some node ∧ node.invocation = frame.withArgs args := by
  unfold Tracker.tryMatch at matched; split at matched
  · rename_i eligible
    obtain ⟨⟨_, _⟩, matchedInv, equal⟩ := Option.map_eq_some_iff.mp matched
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj equal
    obtain ⟨frame, parents, _, selected, rfl⟩ := Auth.Tracker.extendMatch_success matchedInv
    obtain ⟨node, located, same⟩ := selected.invocationMatches
    exact ⟨eligible.1, eligible.2, eligible.1, selected.fresh, List.mem_cons_self, frame, parents, node, ‹_›, located, same⟩
  · contradiction

theorem consumeFirst_success {current : Option Auth.ContractId} {who : Auth.ContractId}
    {args : Auth.Args RuntimeVal} {trackers next : TrackerSet}
    (success : consumeFirst current who args trackers = some next) :
    ∃ before selected after path consumed,
      trackers = before ++ selected :: after ∧ next = before ++ consumed :: after ∧
      selected.tryMatch current who args = some (path, consumed) ∧
      ∀ skipped ∈ before, skipped.tryMatch current who args = none :=
  Auth.consumeFirst_success success

private def unexpectedType : HostError := .hostError 8 8
private def valueUnexpectedSize : HostError := .hostError 8 9
private def badSize : HostError := .hostError 4 9
private def badKey : HostError := .hostError 4 2
private def badIndex : HostError := .hostError 4 1

private def readFields (value : RuntimeVal) (keys : List String) : Except HostError (List RuntimeVal) := do
  let .map entries := value | throw unexpectedType
  unless entries.length = keys.length do throw badSize
  (keys.zip entries).mapM fun (expected, key, field) => do
    let .symbol actual := key | throw unexpectedType
    unless actual = expected.toUTF8 do throw badKey
    return field

private def asVector : RuntimeVal → Except HostError (List RuntimeVal)
  | .vector values => .ok values | _ => .error unexpectedType

private def readBytes32 (value : RuntimeVal) : Except HostError (BitVec 256) := do
  let .bytes bytes := value | throw unexpectedType
  (Int256Codec.u256_val_from_be_bytes bytes).mapError fun _ => valueUnexpectedSize

private def decodeExecutable (value : RuntimeVal) : Except HostError ContractTtl.Executable := do
  let fields ← asVector value
  let some discriminant := fields[0]? | throw badIndex
  let .symbol name := discriminant | throw unexpectedType
  if name = "Wasm".toUTF8 then
    let some hashVal := fields[1]? | throw badIndex
    return .wasm (← readBytes32 hashVal)
  else if name = "StellarAsset".toUTF8 then return .stellarAsset
  else if name = "ExternalRef".toUTF8 then
    let some refVal := fields[1]? | throw badIndex
    let [owner, tagVal] ← readFields refVal ["owner", "tag"] | throw badSize
    match owner with | .address _ | .contractAddress _ => pure () | _ => throw unexpectedType
    let .string tag := tagVal | throw unexpectedType
    return .externalRef ⟨owner, tag⟩
  else throw (.hostError 8 2)

private def decodeCreateContract (invokerContract : Auth.ContractId)
    (executableVal saltVal : RuntimeVal) (constructorArgs : List RuntimeVal) :
    Except HostError (Option (Auth.Tree RuntimeVal)) := do
  let executable ← decodeExecutable executableVal
  let salt ← readBytes32 saltVal
  if executable = .stellarAsset then throw Auth.invalidInput
  return some (.node ⟨invokerContract, Auth.creationFrameMarker,
    [.contractAddress invokerContract, .bytes (Int256Codec.u256_val_to_be_bytes salt),
      ContractCreation.executableValue executable, .vector constructorArgs]⟩ [])

private def decodeEntry (invokerContract : Auth.ContractId) :
    Nat → RuntimeVal → Except HostError (Option (Auth.Tree RuntimeVal))
  | 0, _ => .error (.hostError 2 5)
  | depth + 1, entry => do
    let fields ← asVector entry
    let some discriminant := fields[0]? | throw badIndex
    let .symbol name := discriminant | throw unexpectedType
    if name = "Contract".toUTF8 then
      let some payload := fields[1]? | throw badIndex
      let [context, subInvocations] ← readFields payload ["context", "sub_invocations"] | throw badSize
      let [argVector, address, fnName] ← readFields context ["args", "contract", "fn_name"] | throw badSize
      let args ← asVector argVector
      let contract ← match address with
        | .contractAddress id => pure (some id) | .address _ => pure none | _ => throw unexpectedType
      let .symbol functionBytes := fnName | throw unexpectedType
      let some function := String.fromUTF8? functionBytes | throw (.hostError 8 2)
      let children ← asVector subInvocations
      let decoded ← children.mapM (decodeEntry invokerContract depth)
      return contract.map fun contractId => .node ⟨contractId, function, args⟩ (decoded.filterMap id)
    else if name = "CreateContractHostFn".toUTF8 then
      let some payload := fields[1]? | throw badIndex
      let [executableVal, saltVal] ← readFields payload ["executable", "salt"] | throw badSize
      decodeCreateContract invokerContract executableVal saltVal []
    else if name = "CreateContractWithCtorHostFn".toUTF8 then
      let some payload := fields[1]? | throw badIndex
      let [ctorVal, executableVal, saltVal] ←
        readFields payload ["constructor_args", "executable", "salt"] | throw badSize
      decodeCreateContract invokerContract executableVal saltVal (← asVector ctorVal)
    else throw (.hostError 8 2)

/-- Decode the guest invocation forest with the calling contract as deployer for
    creation host-function entries. Account-address nodes cannot match contract frames. -/
def decodeWithInvoker (invokerContract : Auth.ContractId) (entries : List RuntimeVal) :
    Except HostError (List (Auth.Tree RuntimeVal)) :=
  (entries.mapM (decodeEntry invokerContract 100)).map (·.filterMap id)

def decode (entries : List RuntimeVal) : Except HostError (List (Auth.Tree RuntimeVal)) :=
  decodeWithInvoker 0 entries

theorem decode_empty : decode [] = .ok [] := rfl
theorem decode_empty_enum : decode [.vector []] = .error badIndex := rfl
theorem decode_wrong_entry_type : decode [.void] = .error unexpectedType := rfl

theorem decode_contract_leaf (contractId : Auth.ContractId) (fnBytes : ByteArray)
    (fnName : String) (args : List RuntimeVal) (validName : String.fromUTF8? fnBytes = some fnName) :
    decode [.vector [.symbol "Contract".toUTF8,
      .map [(.symbol "context".toUTF8, .map [(.symbol "args".toUTF8, .vector args),
        (.symbol "contract".toUTF8, .contractAddress contractId), (.symbol "fn_name".toUTF8, .symbol fnBytes)]),
        (.symbol "sub_invocations".toUTF8, .vector [])]]] = .ok [.node ⟨contractId, fnName, args⟩ []] := by
  simp [decode, decodeWithInvoker, decodeEntry, asVector, readFields, validName,
    Bind.bind, Except.bind, Pure.pure, Except.pure, Except.map, List.mapM, List.mapM.loop] <;> rfl

private theorem decodeWithInvoker_create (invoker : Auth.ContractId) (execVal saltVal : RuntimeVal) :
    decodeWithInvoker invoker [.vector [.symbol "CreateContractHostFn".toUTF8,
      .map [(.symbol "executable".toUTF8, execVal), (.symbol "salt".toUTF8, saltVal)]]] =
      (decodeCreateContract invoker execVal saltVal []).map Option.toList := by
  have h1 : ("CreateContractHostFn".toByteArray = "Contract".toByteArray) = False := by decide
  simp [decodeWithInvoker, List.mapM, List.mapM.loop, decodeEntry, asVector, readFields, h1,
    Bind.bind, Except.bind, Pure.pure, Except.pure, Except.map]
  cases decodeCreateContract invoker execVal saltVal [] <;> rfl

private theorem decodeWithInvoker_createWithCtor (invoker : Auth.ContractId)
    (ctorArgs : List RuntimeVal) (execVal saltVal : RuntimeVal) :
    decodeWithInvoker invoker [.vector [.symbol "CreateContractWithCtorHostFn".toUTF8,
      .map [(.symbol "constructor_args".toUTF8, .vector ctorArgs),
            (.symbol "executable".toUTF8, execVal), (.symbol "salt".toUTF8, saltVal)]]] =
      (decodeCreateContract invoker execVal saltVal ctorArgs).map Option.toList := by
  have h1 : ("CreateContractWithCtorHostFn".toByteArray = "Contract".toByteArray) = False := by decide
  have h2 : ("CreateContractWithCtorHostFn".toByteArray = "CreateContractHostFn".toByteArray) = False := by decide
  simp [decodeWithInvoker, List.mapM, List.mapM.loop, decodeEntry, asVector, readFields, h1, h2,
    Bind.bind, Except.bind, Pure.pure, Except.pure, Except.map]
  cases decodeCreateContract invoker execVal saltVal ctorArgs <;> rfl

private theorem decodeExecutable_wasm (h : Auth.ContractId) :
    decodeExecutable (ContractCreation.executableValue (.wasm h)) = .ok (.wasm h) := by
  simp [decodeExecutable, ContractCreation.executableValue, asVector, readBytes32,
    Int256Codec.u256_be_bytes_roundtrip, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.mapError]

private theorem decodeExecutable_stellarAsset :
    decodeExecutable (ContractCreation.executableValue .stellarAsset) = .ok .stellarAsset := by
  have h1 : ("StellarAsset".toByteArray = "Wasm".toByteArray) = False := by decide
  simp [decodeExecutable, ContractCreation.executableValue, asVector, h1, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem decodeWithInvoker_create_contract (invokerContract wasmHash salt : Auth.ContractId) :
    decodeWithInvoker invokerContract [.vector [.symbol "CreateContractHostFn".toUTF8,
      .map [(.symbol "executable".toUTF8, ContractCreation.executableValue (.wasm wasmHash)),
            (.symbol "salt".toUTF8, .bytes (Int256Codec.u256_val_to_be_bytes salt))]]] =
      .ok [.node ⟨invokerContract, Auth.creationFrameMarker,
        [.contractAddress invokerContract, .bytes (Int256Codec.u256_val_to_be_bytes salt),
          ContractCreation.executableValue (.wasm wasmHash), .vector []]⟩ []] := by
  rw [decodeWithInvoker_create]
  simp [decodeCreateContract, decodeExecutable_wasm, readBytes32, Int256Codec.u256_be_bytes_roundtrip,
    Bind.bind, Except.bind, Pure.pure, Except.pure, Except.map, Except.mapError]

theorem decodeWithInvoker_create_contract_with_ctor (invokerContract wasmHash salt : Auth.ContractId)
    (ctorArgs : List RuntimeVal) :
    decodeWithInvoker invokerContract [.vector [.symbol "CreateContractWithCtorHostFn".toUTF8,
      .map [(.symbol "constructor_args".toUTF8, .vector ctorArgs),
            (.symbol "executable".toUTF8, ContractCreation.executableValue (.wasm wasmHash)),
            (.symbol "salt".toUTF8, .bytes (Int256Codec.u256_val_to_be_bytes salt))]]] =
      .ok [.node ⟨invokerContract, Auth.creationFrameMarker,
        [.contractAddress invokerContract, .bytes (Int256Codec.u256_val_to_be_bytes salt),
          ContractCreation.executableValue (.wasm wasmHash), .vector ctorArgs]⟩ []] := by
  rw [decodeWithInvoker_createWithCtor]
  simp [decodeCreateContract, decodeExecutable_wasm, readBytes32, Int256Codec.u256_be_bytes_roundtrip,
    Bind.bind, Except.bind, Pure.pure, Except.pure, Except.map, Except.mapError]

theorem decodeWithInvoker_rejects_stellar_asset (invokerContract salt : Auth.ContractId) :
    decodeWithInvoker invokerContract [.vector [.symbol "CreateContractHostFn".toUTF8,
      .map [(.symbol "executable".toUTF8, ContractCreation.executableValue .stellarAsset),
            (.symbol "salt".toUTF8, .bytes (Int256Codec.u256_val_to_be_bytes salt))]]] =
      .error (.hostError 9 2) := by
  rw [decodeWithInvoker_create]
  simp [decodeCreateContract, decodeExecutable_stellarAsset, readBytes32, Int256Codec.u256_be_bytes_roundtrip,
    Auth.invalidInput, Bind.bind, Except.bind, Except.map, Except.mapError, throw, throwThe, MonadExceptOf.throw]

theorem decodeWithInvoker_rejects_bad_salt_size (invokerContract wasmHash : Auth.ContractId)
    (saltBytes : ByteArray) (bad : saltBytes.size ≠ 32) :
    decodeWithInvoker invokerContract [.vector [.symbol "CreateContractHostFn".toUTF8,
      .map [(.symbol "executable".toUTF8, ContractCreation.executableValue (.wasm wasmHash)),
            (.symbol "salt".toUTF8, .bytes saltBytes)]]] = .error (.hostError 8 9) := by
  have parsed := Int256Codec.u256_val_from_be_bytes_spec saltBytes
  cases h : Int256Codec.u256_val_from_be_bytes saltBytes with
  | ok _ => simp [h, Except.map, bad] at parsed
  | error _ =>
    rw [decodeWithInvoker_create]
    simp [decodeCreateContract, decodeExecutable_wasm, readBytes32, h, valueUnexpectedSize,
      Bind.bind, Except.bind, Except.map, Except.mapError]

theorem decodeWithInvoker_rejects_bad_salt_type (invokerContract wasmHash : Auth.ContractId) :
    decodeWithInvoker invokerContract [.vector [.symbol "CreateContractHostFn".toUTF8,
      .map [(.symbol "executable".toUTF8, ContractCreation.executableValue (.wasm wasmHash)),
            (.symbol "salt".toUTF8, .u32 0)]]] = .error (.hostError 8 8) := by
  rw [decodeWithInvoker_create]
  simp [decodeCreateContract, decodeExecutable_wasm, readBytes32, unexpectedType,
    Bind.bind, Except.bind, Except.map, throw, throwThe, MonadExceptOf.throw]

end SorobanLean.Host.InvokerAuth
