import NativeWasmiHostCall.Call
import SorobanLean.Wasm.Artifact
import NativeDispatchX2.ArtifactBytes

namespace NativeDispatchX2.WasmiAddress

open SorobanLean Wasm
open NativeWasmiHostCall (Callback Frame Instruction Lookup)

inductive Kind where
  | instanceHandle | function | trampoline

/-- An absolute arena slot guarded by the owning Store's StoreIdx. The
function slot here is after decoding Wasmi's nonzero index encoding. -/
structure Stored (_ : Kind) where
  owner : BitVec 32
  slot : Nat

def resolve (owner : BitVec 32) (arena : Array α) (handle : Stored kind) : Option α :=
  if handle.owner = owner then arena[handle.slot]? else none

theorem resolve_foreign (owner : BitVec 32) (arena : Array α) (handle : Stored kind)
    (foreign : handle.owner ≠ owner) : resolve owner arena handle = none := by
  simp [resolve, foreign]

theorem resolve_append (owner : BitVec 32) (arena : Array α) (value : α) :
    resolve owner (arena.push value) (⟨owner, arena.size⟩ : Stored kind) = some value := by
  simp [resolve]

/-- Rust FuncIdx stores the one-based arena index in NonZeroU32. -/
def encodedFuncIndex (slot : Nat) : BitVec 32 := BitVec.ofNat 32 (slot + 1)

theorem func_index_roundtrip (slot : Nat) (fits : slot + 1 < 2 ^ 32) :
    (encodedFuncIndex slot).toNat ≠ 0 ∧
      (encodedFuncIndex slot).toNat - 1 = slot := by
  rw [encodedFuncIndex, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  omega

inductive FunctionEntity where
  | host (trampoline : Stored .trampoline)
  | wasm (compiled : Nat) (moduleInstance : Stored .instanceHandle)

structure InstanceEntity where
  functions : Array (Stored .function)
  run : Stored .function

structure StoreArenas (σ : Type) where
  owner : BitVec 32
  instances : Array (Option InstanceEntity)
  functions : Array FunctionEntity
  trampolines : Array (Callback σ)

/-- The fixture has one checked typed host import followed by its one
defined function. Export 'run' refers to module function 1. The pending
instance is filled in its original slot once instantiation finishes. -/
def instantiate (arena : StoreArenas σ) (compiled : Nat) (callback : Callback σ) : StoreArenas σ :=
  let owner := arena.owner
  let trampoline : Stored .trampoline := ⟨owner, arena.trampolines.size⟩
  let imported : Stored .function := ⟨owner, arena.functions.size⟩
  let pending : Stored .instanceHandle := ⟨owner, arena.instances.size⟩
  let afterImport := arena.functions.push (.host trampoline)
  let defined : Stored .function := ⟨owner, afterImport.size⟩
  let functions := afterImport.push (.wasm compiled pending)
  let instanceEntity : InstanceEntity := ⟨#[imported, defined], defined⟩
  let instances := (arena.instances.push none).setIfInBounds pending.slot (some instanceEntity)
  ⟨owner, instances, functions, arena.trampolines.push callback⟩

def instanceAt (arena : StoreArenas σ) (handle : Stored .instanceHandle) : Option InstanceEntity :=
  (resolve arena.owner arena.instances handle).join

/-- Wasmi's local module index is first resolved in the linked instance.
The handle's own arena is then selected through the current Store. -/
def StoreArenas.lookup (arena : StoreArenas σ) : Lookup σ :=
  { getFunc := fun instanceSlot index => do
      let linked ← instanceAt arena ⟨arena.owner, instanceSlot⟩
      let handle ← linked.functions[index.toNat]?
      if handle.owner = arena.owner then some handle.slot else none
    resolveFunc := fun functionSlot => do
      match ← resolve arena.owner arena.functions (⟨arena.owner, functionSlot⟩ : Stored .function) with
      | .host trampoline =>
        if trampoline.owner = arena.owner then some (.hostI64 trampoline.slot) else none
      | .wasm _ _ => some .wasm
    trampoline := fun slot => resolve arena.owner arena.trampolines (⟨arena.owner, slot⟩ : Stored .trampoline) }

/-- The CodeMap stores the compiled-function headers separately from the
concatenated instruction allocation. Its first word is reserved. -/
structure CodeMap where
  headers : Array (Option Nat)
  words : Array Instruction

def CodeMap.empty : CodeMap := ⟨#[], #[.other]⟩

/-- The erased body keeps only the Call opcode. The pinned compiled-body
observation independently identifies the other two words and their costs. -/
def fixtureCallWords : Array Instruction := #[.other, .call 0, .other]

def CodeMap.appendFixture (code : CodeMap) : CodeMap :=
  let pending := code.headers.push none
  ⟨pending.setIfInBounds code.headers.size (some code.words.size), code.words ++ fixtureCallWords⟩

/-- Export lookup and root-frame preparation follow the Wasm function
entity's own instance and its compiled header's start address. -/
def prepareRun (arena : StoreArenas σ) (code : CodeMap) (handle : Stored .instanceHandle) : Option Frame := do
  let linked ← instanceAt arena handle
  let .wasm compiled moduleInstance ← resolve arena.owner arena.functions linked.run | none
  let ip ← (code.headers[compiled]?).join
  if moduleInstance.owner = arena.owner ∧ ip < code.words.size then
    some ⟨ip, moduleInstance.slot⟩
  else none

theorem initialized_instance (arena : StoreArenas σ) (compiled : Nat) (callback : Callback σ) :
    instanceAt (instantiate arena compiled callback) ⟨arena.owner, arena.instances.size⟩ =
      some ⟨#[⟨arena.owner, arena.functions.size⟩, ⟨arena.owner, arena.functions.size + 1⟩],
        ⟨arena.owner, arena.functions.size + 1⟩⟩ := by
  simp [instanceAt, instantiate, resolve]

/-- The checked Store interning path preserves the callback identity through
the trampoline allocation, host Func allocation and module slot 0. -/
theorem linked_import (arena : StoreArenas σ) (compiled : Nat) (callback : Callback σ) :
    let store := instantiate arena compiled callback
    let lookup := store.lookup
    lookup.getFunc arena.instances.size 0 = some arena.functions.size ∧
    lookup.resolveFunc arena.functions.size = some (.hostI64 arena.trampolines.size) ∧
    lookup.trampoline arena.trampolines.size = some callback := by
  let store := instantiate arena compiled callback
  have owner : store.owner = arena.owner := rfl
  let tramp : Stored .trampoline := ⟨arena.owner, arena.trampolines.size⟩
  let imported : Stored .function := ⟨arena.owner, arena.functions.size⟩
  let body := FunctionEntity.wasm compiled ⟨arena.owner, arena.instances.size⟩
  have host : resolve arena.owner store.functions imported = some (.host tramp) := by
    change resolve arena.owner ((arena.functions.push (.host tramp)).push body) imported = _
    simp only [resolve, imported, ite_true]
    rw [Array.getElem?_push_lt (by simp)]
    simp
  dsimp only
  change store.lookup.getFunc _ _ = _ ∧ store.lookup.resolveFunc _ = _ ∧ store.lookup.trampoline _ = _
  constructor
  · simp [StoreArenas.lookup, owner, show instanceAt store ⟨arena.owner, arena.instances.size⟩ = _ from
      initialized_instance arena compiled callback]
  · constructor
    · simp [StoreArenas.lookup, owner, host, imported, tramp]
    · exact resolve_append arena.owner arena.trampolines callback

/-- The absolute root, call and return addresses extend with the existing
instruction vector. The saved successor and the callback have the same
instance as the defined root function. -/
theorem fixture_ready (arena : StoreArenas σ) (code : CodeMap) (callback : Callback σ) :
    let store := instantiate arena code.headers.size callback
    let code' := code.appendFixture
    let root : Frame := ⟨code.words.size, arena.instances.size⟩
    let call : Frame := { root with ip := root.ip + 1 }
    let successor : Frame := { call with ip := call.ip + 1 }
    prepareRun store code' ⟨arena.owner, arena.instances.size⟩ = some root ∧
    code'.words[call.ip]? = some (.call 0) ∧ successor.ip < code'.words.size ∧
    store.lookup.getFunc call.instanceId 0 = some arena.functions.size ∧
    store.lookup.resolveFunc arena.functions.size = some (.hostI64 arena.trampolines.size) ∧
    store.lookup.trampoline arena.trampolines.size = some callback := by
  dsimp only
  have entered :
      prepareRun (instantiate arena code.headers.size callback) code.appendFixture
        ⟨arena.owner, arena.instances.size⟩ = some ⟨code.words.size, arena.instances.size⟩ := by
    let appended := arena.functions.push (.host ⟨arena.owner, arena.trampolines.size⟩)
    let entry := FunctionEntity.wasm code.headers.size ⟨arena.owner, arena.instances.size⟩
    have defined : resolve (instantiate arena code.headers.size callback).owner
        (instantiate arena code.headers.size callback).functions
        (⟨arena.owner, arena.functions.size + 1⟩ : Stored .function) = some entry := by
      simpa [instantiate, appended] using
        (resolve_append (kind := .function) arena.owner appended entry)
    unfold prepareRun
    rw [initialized_instance]
    dsimp only [Bind.bind, Option.bind]
    rw [defined]
    simp [CodeMap.appendFixture, fixtureCallWords, entry, instantiate]
  have callWord : (code.words ++ fixtureCallWords)[code.words.size + 1]? = some (.call 0) := by
    rw [Array.getElem?_append_right (by omega)]
    simp [fixtureCallWords]
  exact ⟨entered, callWord, by simp [CodeMap.appendFixture, fixtureCallWords],
    linked_import arena code.headers.size callback⟩

theorem fresh_fixture_ready (owner : BitVec 32) (callback : Callback σ) :
    let store := instantiate ⟨owner, #[], #[], #[]⟩ 0 callback
    let code := CodeMap.empty.appendFixture
    prepareRun store code ⟨owner, 0⟩ = some ⟨1, 0⟩ ∧
    code.words[2]? = some (.call 0) ∧ 3 < code.words.size ∧
    store.lookup.getFunc 0 0 = some 0 ∧
    store.lookup.resolveFunc 0 = some (.hostI64 0) ∧
    store.lookup.trampoline 0 = some callback := by
  exact fixture_ready ⟨owner, #[], #[], #[]⟩ CodeMap.empty callback

def fixtureShape (core : Module) : Prop :=
  core.types = #[⟨#[], some .i64⟩] ∧ core.imports = #[⟨"x", "2", 0⟩] ∧
    core.functions = #[⟨0, #[], [.call 0]⟩] ∧ core.exports = #[⟨"run", .func, 1⟩]

private def fixtureCore : Module := {
  types := #[⟨#[], some .i64⟩]
  imports := #[⟨"x", "2", 0⟩]
  functions := #[⟨0, #[], [.call 0]⟩]
  exports := #[⟨"run", .func, 1⟩]
  custom := #[("contractenvmetav0", ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 30, 0, 0, 0, 0])]
}

set_option maxRecDepth 8192 in
theorem exact_fixture_shape : Artifact.Satisfies NativeDispatchX2.ArtifactBytes.bytes 30 fixtureShape := by
  refine ⟨⟨fixtureCore, ⟨30, 0⟩, ?_, ?_, ?_⟩, rfl, rfl, rfl, rfl⟩ <;> cbv

end NativeDispatchX2.WasmiAddress

#audit_soroban_theorem NativeDispatchX2.WasmiAddress.resolve_foreign
#audit_soroban_theorem NativeDispatchX2.WasmiAddress.resolve_append
#audit_soroban_theorem NativeDispatchX2.WasmiAddress.func_index_roundtrip
#audit_soroban_theorem NativeDispatchX2.WasmiAddress.initialized_instance
#audit_soroban_theorem NativeDispatchX2.WasmiAddress.linked_import
#audit_soroban_theorem NativeDispatchX2.WasmiAddress.fixture_ready
#audit_soroban_theorem NativeDispatchX2.WasmiAddress.fresh_fixture_ready
#audit_soroban_artifact_theorem NativeDispatchX2.WasmiAddress.exact_fixture_shape for NativeDispatchX2.ArtifactBytes.bytes
