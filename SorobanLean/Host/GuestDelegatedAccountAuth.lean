import SorobanLean.Host.DelegatedAccountAuth
import SorobanLean.Host.GuestObjects
import SorobanLean.Wasm.SorobanMeta

namespace SorobanLean.Host.GuestDelegatedAccountAuth

open SorobanLean.Wasm
open GuestObjects (Table Word)
open DelegatedAccountAuth (Check Context Error Frame Stack)

private inductive Operation where
  | getSigners
  | delegate

private def operation (imported : Import) : Option Operation :=
  match imported.moduleName, imported.fieldName with
  | "a", "9" => some .getSigners
  | "a", "a" => some .delegate
  | _, _ => none

private def Operation.params : Operation → Array Wasm.ValType
  | .getSigners => #[]
  | .delegate => #[.i64]

def supports (imported : Import) : Bool := (operation imported).isSome

def linkImport (wasm : Module) (imported : Import) : Except Trap Unit := do
  let some op := operation imported | throw .unsupportedImport
  let version ← (SorobanMeta.check wasm).mapError fun error =>
    .hostError error.scError.1 error.scError.2
  if version.protocol < 27 then throw (.hostError 1 6)
  let some signature := wasm.types[imported.typeIndex]? | throw .badIndex
  unless signature.params == op.params && signature.result == some .i64 do throw .typeMismatch

def errorTrap : Error → Trap
  | .contextInternal => .hostError 2 7
  | .contextInvalidAction => .hostError 2 6
  | .authInternal => .hostError 9 7
  | .authInvalidInput => .hostError 9 2
  | .objectInternal => .hostError 4 7

structure State (σ : Type) where
  auth : Stack
  objects : Table := #[]
  extension : σ

structure CheckReply (σ : Type) where
  result : Except Trap RuntimeVal
  frame : Frame
  extension : σ

/-- Execute the classic signature verifier or the internal custom
    `__check_auth` identified by the target. The callback gets its own call
    context and returns the host-checked result, active authentication scope,
    and additional caller state. A contract error return has already become
    a trap at this boundary. Successful checks preserve the active path so
    the host can pop exactly one delegated frame. -/
abbrev CheckCallback (σ : Type) := Check → Frame → σ → CheckReply σ

def readAddress (table : Table) (wire : Word) : Except Trap RuntimeVal :=
  GuestObjects.readAddress table (GuestObjects.canonicalObjectWord wire)

def encodeSigners (table : Table) (signers : List RuntimeVal) : Except Trap (Word × Table) :=
  GuestObjects.alloc table (.vector (signers.map fun value => ⟨value, none⟩))

private def getSigners (context : Context) (state : State σ) : Except Trap (Word × Table) := do
  let signers ← (DelegatedAccountAuth.getSigners context state.auth.head?).mapError errorTrap
  encodeSigners state.objects signers

private def prepare (context : Context) (state : State σ) (wire : Word) :
    Except Trap (Check × Frame) := do
  let address ← readAddress state.objects wire
  (DelegatedAccountAuth.enterDelegation context state.auth.head? address).mapError errorTrap

private def delegate (runCheck : CheckCallback σ) (context : Context) (state : State σ)
    (wire : Word) : Except Trap Word × State σ :=
  match prepare context state wire with
  | .error error => (.error error, state)
  | .ok (check, frame) =>
    let reply := runCheck check frame state.extension
    let checked := { state with auth := reply.frame :: state.auth.drop 1, extension := reply.extension }
    match reply.result with
    | .error error => (.error error, checked)
    | .ok .void =>
      match reply.frame.finishDelegation with
      | .error error => (.error (errorTrap error), checked)
      | .ok next => (.ok Value.fromVoid, { checked with auth := next :: state.auth.drop 1 })
    | .ok _ => (.error GuestObjects.unexpectedType, checked)

/-- Failed authentication leaves its delegated frame active. Enclosing
    rollback restores a tracker only if the savepoint included it. -/
def invoke (runCheck : CheckCallback σ) (context : Context) : VM.Host (State σ) :=
  fun imported args memory state =>
    let transition : Except Trap Word × State σ := match operation imported, args.toList with
      | some .getSigners, [] =>
        match getSigners context state with
        | .ok (wire, objects) => (.ok wire, { state with objects })
        | .error error => (.error error, state)
      | some .delegate, [.i64 wire] => delegate runCheck context state wire
      | none, _ => (.error .unsupportedImport, state)
      | _, _ => (.error .typeMismatch, state)
    let (result, next) := transition
    { result := result.map (fun wire => some (.i64 wire)), memory, state := next }

theorem get_signers_wire (runCheck : CheckCallback σ) (state : State σ)
    (memory : Option MemoryState) {signers : List RuntimeVal}
    (visible : DelegatedAccountAuth.getSigners .checkAuth state.auth.head? = .ok signers)
    (capacity : state.objects.size < 2^31) :
    invoke runCheck .checkAuth ⟨"a", "9", 0⟩ #[] memory state =
      { result := .ok (some (.i64 (GuestObjects.reference state.objects.size 75)))
        memory
        state := { state with objects := state.objects.push (.vector (signers.map fun value => ⟨value, none⟩)) } } := by
  simp [invoke, operation, getSigners, visible, encodeSigners, GuestObjects.alloc, capacity,
    GuestObjects.Object.tag, Except.mapError, Except.map, Bind.bind, Except.bind]

theorem get_signers_non_auth_contract (runCheck : CheckCallback σ) (state : State σ)
    (memory : Option MemoryState) :
    invoke runCheck .contract ⟨"a", "9", 0⟩ #[] memory state =
      { result := .error (.hostError 2 6), memory, state } := rfl

theorem delegate_non_auth_contract (runCheck : CheckCallback σ) (state : State σ)
    (memory : Option MemoryState) (wire : Word) {address : RuntimeVal}
    (decoded : readAddress state.objects wire = .ok address) :
    invoke runCheck .contract ⟨"a", "a", 0⟩ #[.i64 wire] memory state =
      { result := .error (.hostError 2 6), memory, state } := by
  simp [invoke, operation, delegate, prepare, decoded, Bind.bind, Except.bind,
    DelegatedAccountAuth.enterDelegation_non_auth_contract, Except.mapError, errorTrap, Except.map]

theorem delegate_success (runCheck : CheckCallback σ) (state : State σ) (memory : Option MemoryState)
    (wire : Word) {address : RuntimeVal} {check : Check} {entered checked restored : Frame}
    {extension : σ}
    (decoded : readAddress state.objects wire = .ok address)
    (selected : DelegatedAccountAuth.enterDelegation .checkAuth state.auth.head? address =
      .ok (check, entered))
    (verified : runCheck check entered state.extension = ⟨.ok .void, checked, extension⟩)
    (popped : checked.finishDelegation = .ok restored) :
    invoke runCheck .checkAuth ⟨"a", "a", 0⟩ #[.i64 wire] memory state =
      { result := .ok (some (.i64 Value.fromVoid)), memory
        state := { state with auth := restored :: state.auth.drop 1, extension } } := by
  simp [invoke, operation, delegate, prepare, decoded, selected, verified, popped,
    Except.map, Except.mapError, Bind.bind, Except.bind]

theorem delegate_failure_retains_active_scope (runCheck : CheckCallback σ) (state : State σ)
    (memory : Option MemoryState) (wire : Word)
    {address : RuntimeVal} {check : Check} {entered checked : Frame} {extension : σ} {trap : Trap}
    (decoded : readAddress state.objects wire = .ok address)
    (selected : DelegatedAccountAuth.enterDelegation .checkAuth state.auth.head? address =
      .ok (check, entered))
    (failed : runCheck check entered state.extension = ⟨.error trap, checked, extension⟩) :
    invoke runCheck .checkAuth ⟨"a", "a", 0⟩ #[.i64 wire] memory state =
      { result := .error trap, memory
        state := { state with auth := checked :: state.auth.drop 1, extension } } := by
  simp [invoke, operation, delegate, prepare, decoded, selected, failed, Except.map,
    Except.mapError, Bind.bind, Except.bind]

theorem delegate_failure_restores_included_savepoint (runCheck : CheckCallback σ)
    (state : State σ) (memory : Option MemoryState) (wire : Word) (snapshot : Stack)
    {address : RuntimeVal} {check : Check} {entered checked : Frame} {extension : σ} {trap : Trap}
    (decoded : readAddress state.objects wire = .ok address)
    (selected : DelegatedAccountAuth.enterDelegation .checkAuth state.auth.head? address =
      .ok (check, entered))
    (failed : runCheck check entered state.extension = ⟨.error trap, checked, extension⟩) :
    DelegatedAccountAuth.withSavepoint snapshot
      (fun _ =>
        let reply := invoke runCheck .checkAuth ⟨"a", "a", 0⟩ #[.i64 wire] memory state
        reply.result.map (·, reply.state.auth)) = (.error trap, snapshot) := by
  apply DelegatedAccountAuth.withSavepoint_rollback
  rw [delegate_failure_retains_active_scope runCheck state memory wire decoded selected failed]
  rfl

theorem get_signers_link (wasm : Module) (index : Nat) {version : SorobanMeta.InterfaceVersion}
    (metadata : SorobanMeta.check wasm = .ok version) (protocol : 27 ≤ version.protocol)
    (signature : wasm.types[index]? = some ⟨#[], some .i64⟩) :
    linkImport wasm ⟨"a", "9", index⟩ = .ok () := by
  simp [linkImport, operation, metadata, UInt32.not_lt.mpr protocol, signature, Operation.params,
    Except.mapError, Bind.bind, Except.bind]
  rfl

theorem delegate_link (wasm : Module) (index : Nat) {version : SorobanMeta.InterfaceVersion}
    (metadata : SorobanMeta.check wasm = .ok version) (protocol : 27 ≤ version.protocol)
    (signature : wasm.types[index]? = some ⟨#[.i64], some .i64⟩) :
    linkImport wasm ⟨"a", "a", index⟩ = .ok () := by
  simp [linkImport, operation, metadata, UInt32.not_lt.mpr protocol, signature, Operation.params,
    Except.mapError, Bind.bind, Except.bind]
  rfl

end SorobanLean.Host.GuestDelegatedAccountAuth
