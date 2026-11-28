import SorobanLean.Wasm.VM
import SorobanLean.ProofAudit

namespace NativeWasmiHostCall

open SorobanLean.Wasm

abbrev Word := BitVec 64
abbrev FuncIndex := BitVec 32

inductive Instruction where
  | call (index : FuncIndex)
  | callInternal (compiled : Nat)
  | other

structure Lowered where
  instruction : Instruction
  height : Nat
  blockFuel : Option (BitVec 32)

/-- The call charge is added to an existing ConsumeFuel instruction.
An unmetered control frame carries no such instruction. -/
def bumpCallFuel (fuel : Option (BitVec 32)) (callCost : Word) : Option (Option (BitVec 32)) :=
  match fuel with
  | none => some none
  | some before =>
    let amount := before.toNat + callCost.toNat
    if amount < 2 ^ 32 then some (some (BitVec.ofNat 32 amount)) else none

def lowerDirect (index : FuncIndex) (importCount : Nat) (compiled : Array Nat)
    (height : Nat) (blockFuel : Option (BitVec 32)) (callCost : Word) : Option Lowered := do
  let fuel ← bumpCallFuel blockFuel callCost
  let instruction ← if index.toNat < importCount then some (.call index)
    else compiled[index.toNat - importCount]?.map Instruction.callInternal
  some ⟨instruction, height + 1, fuel⟩

theorem lower_import (index : FuncIndex) (importCount : Nat) (compiled : Array Nat)
    (height : Nat) (blockFuel : Option (BitVec 32)) (callCost : Word)
    (fuel : Option (BitVec 32)) (imported : index.toNat < importCount)
    (charged : bumpCallFuel blockFuel callCost = some fuel) :
    lowerDirect index importCount compiled height blockFuel callCost =
      some ⟨.call index, height + 1, fuel⟩ := by
  simp [lowerDirect, charged, imported]

theorem call_fuel_bump (before : BitVec 32) (cost : Word) (after : BitVec 32)
    (bumped : bumpCallFuel (some before) cost = some (some after)) :
    after.toNat = before.toNat + cost.toNat := by
  simp only [bumpCallFuel] at bumped
  split at bumped
  next bound =>
    have eq := Option.some.inj (Option.some.inj bumped)
    rw [← eq, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt bound
  next => contradiction

structure Fuel where
  remaining : Word
  total : Word

/-- Admission at ConsumeFuel precedes the call. It deducts the aggregate
block amount from the store's remaining fuel, and preserves the total. -/
def consumeBlock (fuel : Fuel) (amount : BitVec 32) : Option Fuel :=
  if amount.toNat ≤ fuel.remaining.toNat then
    some { fuel with remaining := fuel.remaining - amount.zeroExtend 64 }
  else none

theorem consume_block_exact (fuel after : Fuel) (amount : BitVec 32)
    (admitted : consumeBlock fuel amount = some after) :
    after.total = fuel.total ∧ after.remaining.toNat + amount.toNat = fuel.remaining.toNat := by
  have width : (amount.zeroExtend 64).toNat = amount.toNat := by
    have bounded := amount.isLt
    simp
    omega
  simp only [consumeBlock] at admitted
  split at admitted
  next room =>
    cases admitted
    have le : amount.zeroExtend 64 ≤ fuel.remaining := BitVec.le_def.mpr (by rwa [width])
    exact ⟨rfl, by
      change (fuel.remaining - amount.zeroExtend 64).toNat + amount.toNat = fuel.remaining.toNat
      rw [BitVec.toNat_sub_of_le le, width, Nat.sub_add_cancel room]⟩
  next => contradiction

structure Store (σ : Type) where
  data : σ
  fuel : Fuel

structure Caller (σ : Type) where
  store : Store σ
  instanceId : Option Nat

structure Frame where
  ip : Nat
  instanceId : Nat

/-- Top-first live slots. Spare slots start immediately above the cursor
and proceed in increasing physical address order. -/
structure Values where
  live : List Word
  spare : List Word

structure Active (σ : Type) where
  frame : Frame
  callers : List Frame
  values : Values
  store : Store σ

abbrev Callback (σ : Type) := Caller σ → Except Trap Int64 × Store σ

inductive Entity where
  | wasm
  | hostI64 (trampoline : Nat)

/-- The imported handle and trampoline are resolved through the linked
store. A callback abstracts the typed closure behind the trampoline Arc. -/
structure Lookup (σ : Type) where
  getFunc : Nat → FuncIndex → Option Nat
  resolveFunc : Nat → Option Entity
  trampoline : Nat → Option (Callback σ)

inductive NativeTrap where
  | stackOverflow
  | hostResult (trap : Trap)

inductive TaggedTrap where
  | wasm (trap : NativeTrap)
  | host (function : Nat) (trap : NativeTrap)

def TaggedTrap.payload : TaggedTrap → NativeTrap
  | .wasm trap | .host _ trap => trap

inductive Outcome (σ : Type) where
  | resume (state : Active σ)
  | trapped (tag : TaggedTrap) (frames : List Frame) (values : Values) (store : Store σ)

/-- Reserve the one slot required by a nullary one-result call. When the
backing list is full Wasmi grows it by the requested new live length. -/
def reserveOne (values : Values) (maximum : Nat) : Option Values :=
  let newLen := values.live.length + 1
  if newLen ≤ maximum then
    match values.spare with
    | [] => some { values with spare := List.replicate newLen 0 }
    | _ :: _ => some values
  else none

def extendZero (values : Values) : Option Values :=
  match values.spare with
  | _ :: spare => some ⟨0 :: values.live, spare⟩
  | [] => none

def encodeI64 (value : Int64) : Word :=
  value.toUInt64.toBitVec

theorem encode_i64_word (word : Word) :
    encodeI64 (Int64.ofUInt64 (UInt64.ofBitVec word)) = word := by
  rfl

/-- The top slot is the singleton result slice. The typed wrapper decodes
zero arguments and encodes the i64 only after the callback succeeds. A
trap removes the temporary slot but retains the caller's store effects. -/
def callHost (func trampoline : Nat) (saved : Frame) (frames : List Frame) (values : Values)
    (store : Store σ) (lookup : Lookup σ) (maximum : Nat) : Option (Outcome σ) :=
  match reserveOne values maximum with
  | none => some (.trapped (.host func .stackOverflow) (saved :: frames) values store)
  | some reserved => do
    let extended ← extendZero reserved
    let slot :: live := extended.live | none
    let callback ← lookup.trampoline trampoline
    let (reply, nextStore) := callback ⟨store, some saved.instanceId⟩
    match reply with
    | .ok result =>
      some (.resume ⟨saved, frames, ⟨encodeI64 result :: live, extended.spare⟩, nextStore⟩)
    | .error trap =>
      some (.trapped (.host func (.hostResult trap)) (saved :: frames)
        ⟨live, slot :: extended.spare⟩ nextStore)

/-- The current frame has already been popped by Executor::new. Call
saves its successor and current instance. The success path pops that
same saved frame before dispatching the next Wasm instruction. -/
def callStep (code : Array Instruction) (lookup : Lookup σ) (state : Active σ)
    (recursion maximum : Nat) : Option (Outcome σ) := do
  let .call index ← code[state.frame.ip]? | none
  let func ← lookup.getFunc state.frame.instanceId index
  let saved : Frame := { state.frame with ip := state.frame.ip + 1 }
  if saved.ip < code.size then
    if state.callers.length = recursion then
      some (.trapped (.wasm .stackOverflow) state.callers state.values state.store)
    else
      let .hostI64 tramp ← lookup.resolveFunc func | none
      callHost func tramp saved state.callers state.values state.store lookup maximum
  else none

theorem reserve_one_full (values : Values) (maximum : Nat)
    (room : values.live.length + 1 ≤ maximum) (full : values.spare = []) :
    reserveOne values maximum = some ⟨values.live, 0 :: List.replicate values.live.length 0⟩ := by
  simp [reserveOne, room, full, List.replicate_succ]

theorem value_overflow (func trampoline : Nat) (saved : Frame) (frames : List Frame) (values : Values)
    (store : Store σ) (lookup : Lookup σ) (maximum : Nat)
    (full : maximum < values.live.length + 1) :
    callHost func trampoline saved frames values store lookup maximum =
      some (.trapped (.host func .stackOverflow) (saved :: frames) values store) := by
  simp [callHost, reserveOne, Nat.not_le.mpr full]

theorem recursion_overflow (code : Array Instruction) (lookup : Lookup σ) (state : Active σ)
    (recursion maximum : Nat) (index : FuncIndex) (func : Nat)
    (instruction : code[state.frame.ip]? = some (.call index))
    (resolved : lookup.getFunc state.frame.instanceId index = some func)
    (bounded : state.frame.ip + 1 < code.size) (full : state.callers.length = recursion) :
    callStep code lookup state recursion maximum =
      some (.trapped (.wasm .stackOverflow) state.callers state.values state.store) := by
  simp [callStep, instruction, resolved, bounded, full]

/-- The reusable call boundary covers all caller/store identities, i64
words and host traps once the direct instruction, linked entity and
typed trampoline are selected. A growth allocation changes only spare
capacity. The result slot is always written or removed before resumption. -/
theorem linked_call (code : Array Instruction) (lookup : Lookup σ) (state : Active σ)
    (recursion maximum : Nat) (index : FuncIndex) (func trampoline : Nat) (callback : Callback σ)
    (instruction : code[state.frame.ip]? = some (.call index))
    (resolved : lookup.getFunc state.frame.instanceId index = some func)
    (entity : lookup.resolveFunc func = some (.hostI64 trampoline))
    (closure : lookup.trampoline trampoline = some callback)
    (bounded : state.frame.ip + 1 < code.size)
    (callRoom : state.callers.length ≠ recursion)
    (valueRoom : state.values.live.length + 1 ≤ maximum) :
    let saved : Frame := { state.frame with ip := state.frame.ip + 1 }
    let tail := match state.values.spare with
      | [] => List.replicate state.values.live.length 0
      | _ :: spare => spare
    let (reply, nextStore) := callback ⟨state.store, some state.frame.instanceId⟩
    callStep code lookup state recursion maximum =
      some (match reply with
        | .ok result =>
          .resume ⟨saved, state.callers, ⟨encodeI64 result :: state.values.live, tail⟩, nextStore⟩
        | .error trap =>
          .trapped (.host func (.hostResult trap)) (saved :: state.callers)
            ⟨state.values.live, 0 :: tail⟩ nextStore) := by
  cases spare : state.values.spare <;>
    cases reply : (callback ⟨state.store, some state.frame.instanceId⟩).1 <;>
    simp [callStep, instruction, resolved, bounded, callRoom, entity, closure,
      callHost, reserveOne, valueRoom, spare, List.replicate_succ, extendZero, reply]

def valueWord : Value → Word
  | .i32 bits => bits.zeroExtend 64
  | .i64 bits => bits

/-- The same suspended address represents the VM continuation even on a
terminal host trap. The physical frame tail may hold locals, function
parameters and values owned by deeper native frames. -/
def Related (frameWords : List Word) (project : Store σ → τ)
    (memory : Store σ → Option MemoryState) (continuation : Frame → List Instr) :
    Outcome σ → VM.Step τ → Prop
  | .resume n, .next v =>
    n.values.live = v.frame.stack.map valueWord ++ frameWords ∧
      project n.store = v.host ∧ memory n.store = v.inst.memory ∧
      continuation n.frame = v.frame.code
  | .trapped tag@(.host _ (.hostResult _)) (saved :: _) values store,
      .done (.error vmTrap) v =>
    tag.payload = .hostResult vmTrap ∧ values.live = v.frame.stack.map valueWord ++ frameWords ∧
      project store = v.host ∧ memory store = v.inst.memory ∧
      continuation saved = v.frame.code
  | _, _ => False

/-- Compose the direct Wasmi call with the VM's typed import step. A
bridge for a specific host must identify the typed callback's reply and
same-store effects with the VM host transition. -/
theorem vm_call (m : Module) (host : VM.Host τ) (limits : VM.LimitsConfig)
    (vm : VM.State τ) (rest : List Instr) (imported : Import)
    (code : Array Instruction) (lookup : Lookup σ) (state : Active σ)
    (recursion maximum : Nat) (index : FuncIndex) (func trampoline : Nat) (callback : Callback σ)
    (frameWords : List Word) (project : Store σ → τ)
    (memory : Store σ → Option MemoryState) (continuation : Frame → List Instr)
    (isImport : index.toNat < m.imports.size)
    (foundImport : m.imports[index.toNat]? = some imported)
    (foundType : VM.functionType m index.toNat = .ok ⟨#[], some .i64⟩)
    (instruction : code[state.frame.ip]? = some (.call index))
    (resolved : lookup.getFunc state.frame.instanceId index = some func)
    (entity : lookup.resolveFunc func = some (.hostI64 trampoline))
    (closure : lookup.trampoline trampoline = some callback)
    (bounded : state.frame.ip + 1 < code.size)
    (callRoom : state.callers.length ≠ recursion)
    (valueRoom : state.values.live.length + 1 ≤ maximum)
    (stack : state.values.live = vm.frame.stack.map valueWord ++ frameWords)
    (address : continuation { state.frame with ip := state.frame.ip + 1 } = rest)
    (replyMatches : host imported #[] vm.inst.memory vm.host =
      let (reply, nextStore) := callback ⟨state.store, some state.frame.instanceId⟩
      ⟨reply.map (fun i => some (.i64 (encodeI64 i))), memory nextStore, project nextStore⟩) :
    ∃ out, callStep code lookup state recursion maximum = some out ∧
      Related frameWords project memory continuation out
        (VM.step m host limits { vm with frame := { vm.frame with code := .call index.toNat :: rest } }) := by
  have called := linked_call code lookup state recursion maximum index func trampoline callback
    instruction resolved entity closure bounded callRoom valueRoom
  rcases ran : callback ⟨state.store, some state.frame.instanceId⟩ with ⟨reply, nextStore⟩
  dsimp only at called replyMatches
  rw [ran] at called replyMatches
  rw [VM.call_import_step m host limits vm rest index.toNat _ imported isImport foundImport foundType]
  cases reply <;>
    refine ⟨_, called, ?_⟩ <;>
    simp [Related, TaggedTrap.payload, replyMatches, Except.map, Value.type, valueWord, stack, address]

end NativeWasmiHostCall

#audit_soroban_theorem NativeWasmiHostCall.lower_import
#audit_soroban_theorem NativeWasmiHostCall.call_fuel_bump
#audit_soroban_theorem NativeWasmiHostCall.consume_block_exact
#audit_soroban_theorem NativeWasmiHostCall.encode_i64_word
#audit_soroban_theorem NativeWasmiHostCall.reserve_one_full
#audit_soroban_theorem NativeWasmiHostCall.value_overflow
#audit_soroban_theorem NativeWasmiHostCall.recursion_overflow
#audit_soroban_theorem NativeWasmiHostCall.linked_call
#audit_soroban_theorem NativeWasmiHostCall.vm_call
