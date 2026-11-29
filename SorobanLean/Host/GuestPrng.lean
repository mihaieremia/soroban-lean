import SorobanLean.Host.GuestObjects
import SorobanLean.Host.PrngSampling
import SorobanLean.Host.Protocol30Prng

namespace SorobanLean.Host.GuestPrng

open SorobanLean.Wasm
open ChaCha20 (Rng Seed)
open GuestObjects (Table Word)

structure State where
  objects : Table
  base : Option Rng
  frame : Option Rng := none

def select (state : State) : Except Trap (Rng × State) :=
  match state.frame, state.base with
  | some rng, _ => .ok (rng, state)
  | none, some base =>
    let (rng, nextBase) := Protocol30Prng.forFrame base none
    .ok (rng, { state with base := some nextBase, frame := some rng })
  | none, none => .error (.hostError 2 7)

theorem select_fresh (objects : Table) (base : Rng) :
    select ⟨objects, some base, none⟩ =
      let (rng, nextBase) := ChaCha20.derive base
      .ok (rng, ⟨objects, some nextBase, some rng⟩) := rfl

private inductive Operation where
  | reseed | bytes | range | shuffle

private def operation (imported : Import) : Option Operation :=
  match imported.moduleName, imported.fieldName with
  | "p", "_" => some .reseed
  | "p", "0" => some .bytes
  | "p", "1" => some .range
  | "p", "2" => some .shuffle
  | _, _ => none

def supports (imported : Import) : Bool := (operation imported).isSome

def linkImport (wasm : Module) (imported : Import) : Except Trap Unit := do
  let some op := operation imported | throw .unsupportedImport
  let some signature := wasm.types[imported.typeIndex]? | throw .badIndex
  let params := match op with
    | .range => #[ValType.i64, ValType.i64]
    | _ => #[ValType.i64]
  unless signature.params == params && signature.result == some .i64 do throw .typeMismatch

def readSeed (objects : Table) (wire : Word) : Except Trap Seed := do
  let object ← GuestObjects.lookup objects (GuestObjects.canonicalObjectWord wire)
  let .bytes bytes := object | throw GuestObjects.invalidValue
  if length : bytes.data.size = 32 then return ⟨bytes.data, length⟩
  else .error (.hostError 8 9)

def readSize (wire : Word) : Except Trap (BitVec 32) :=
  (GuestObjects.readU32 wire).mapError fun _ => GuestObjects.invalidValue

/-- Limits for the executable model. A full production budget will replace these caps. -/
def maxBytes : Nat := 2 ^ 20
def drawLimit : Nat := 1024

private inductive Output where
  | wire (word : Word)
  | object (object : GuestObjects.Object)

private def draw (state : State) (operation : Rng → Except Trap (Output × Rng)) :
    Except Trap Word × State :=
  match select state with
  | .error error => (.error error, state)
  | .ok (rng, selected) =>
    match operation rng with
    | .error error => (.error error, selected)
    | .ok (output, next) =>
      let advanced := { selected with frame := some next }
      match output with
      | .wire word => (.ok word, advanced)
      | .object object =>
        match GuestObjects.alloc advanced.objects object with
        | .error error => (.error error, advanced)
        | .ok (word, objects) => (.ok word, { advanced with objects })

private def samplingError : PrngSampling.Error → Trap
  | .invalidRange => GuestObjects.invalidValue
  | .exhausted => .resourceLimit

private def execute (state : State) : Operation → List Wasm.Value → Except Trap Word × State
  | .reseed, [.i64 wire] =>
    match readSeed state.objects wire with
    | .error error => (.error error, state)
    | .ok seed => draw state fun _ => .ok (.wire Value.fromVoid, Protocol30Prng.reseed seed)
  | .bytes, [.i64 wire] =>
    match readSize wire with
    | .error error => (.error error, state)
    | .ok size => draw state fun rng =>
      if size.toNat > maxBytes then .error .resourceLimit
      else
        let (bytes, after) := ChaCha20.fillBytes rng size.toNat
        .ok (.object (.bytes ⟨bytes.toArray⟩), after)
  | .range, [.i64 lo, .i64 hi] => draw state fun rng => do
    let (value, after) ← (PrngSampling.inclusive drawLimit rng (.ofBitVec lo) (.ofBitVec hi)).mapError
      samplingError
    return (.wire value.toBitVec, after)
  | .shuffle, [.i64 wire] =>
    match GuestObjects.vectorEntries state.objects (GuestObjects.canonicalObjectWord wire) with
    | .error error => (.error error, state)
    | .ok entries => draw state fun rng => do
      let (values, after) ← (PrngSampling.shuffle drawLimit rng entries.toArray).mapError samplingError
      return (.object (.vector values.toList), after)
  | _, _ => (.error .typeMismatch, state)

def invoke : VM.Host State := fun imported args memory state =>
  let step : Except Trap Word × State := match operation imported with
    | none => (.error .unsupportedImport, state)
    | some op => execute state op args.toList
  let (result, next) := step
  { result := result.map (some ∘ Wasm.Value.i64), memory, state := next }

/-!
Pinned imports `p/_` (reseed), `p/0` (bytes), `p/1` (inclusive range), and
`p/2` (shuffle). Each theorem names that field.

Base-seed derivation (`Protocol30Prng.setupBase`, and the seed that produced
`State.base`) and the host fuel budget are outside these theorems. The frame
generator is the `select` hypothesis. `drawLimit` is the model's draw cap, not
a fuel budget.
-/

theorem reseed_wire (state selected : State) (memory : Option MemoryState) (wire : Word)
    (rng : Rng) (seed : Seed) (read : readSeed state.objects wire = .ok seed)
    (current : select state = .ok (rng, selected)) :
    invoke ⟨"p", "_", 0⟩ #[.i64 wire] memory state =
      { result := .ok (some (.i64 Value.fromVoid)), memory
        state := { selected with frame := some (Protocol30Prng.reseed seed) } } := by
  simp [invoke, operation, execute, read, draw, current, Except.map]

theorem wrong_seed_size_keeps_state (state : State) (memory : Option MemoryState) (wire : Word)
    (bytes : ByteArray)
    (found : GuestObjects.lookup state.objects (GuestObjects.canonicalObjectWord wire) =
      .ok (.bytes bytes)) (length : bytes.size ≠ 32) :
    invoke ⟨"p", "_", 0⟩ #[.i64 wire] memory state =
      { result := .error (.hostError 8 9), memory, state } := by
  simp [invoke, operation, execute, readSeed, found, length, Bind.bind, Except.bind, Except.map]

theorem bytes_wire (state selected : State) (memory : Option MemoryState) (wire : Word)
    (rng : Rng) (size : BitVec 32) (read : readSize wire = .ok size)
    (current : select state = .ok (rng, selected)) (within : size.toNat ≤ maxBytes)
    (capacity : selected.objects.size < 2 ^ 31) :
    let (bytes, next) := ChaCha20.fillBytes rng size.toNat
    invoke ⟨"p", "0", 0⟩ #[.i64 wire] memory state =
      { result := .ok (some (.i64 (GuestObjects.reference selected.objects.size 72))), memory
        state := { selected with
          objects := selected.objects.push (.bytes ⟨bytes.toArray⟩), frame := some next } } := by
  cases produced : ChaCha20.fillBytes rng size.toNat with
  | mk bytes next =>
    simp [invoke, operation, execute, read, draw, current, Nat.not_lt_of_ge within, produced,
      GuestObjects.alloc, capacity, GuestObjects.Object.tag, Except.map]

theorem range_wire (state selected : State) (memory : Option MemoryState) (lo hi : Word)
    (rng after : Rng) (value : UInt64) (current : select state = .ok (rng, selected))
    (sampled : PrngSampling.inclusive drawLimit rng (.ofBitVec lo) (.ofBitVec hi) =
      .ok (value, after)) :
    invoke ⟨"p", "1", 0⟩ #[.i64 lo, .i64 hi] memory state =
      { result := .ok (some (.i64 value.toBitVec)), memory
        state := { selected with frame := some after } } := by
  simp [invoke, operation, execute, draw, current, sampled, Except.mapError, Bind.bind, Except.bind,
    Pure.pure, Except.pure, Except.map]

theorem reversed_range_preserves_selected_frame (state selected : State)
    (memory : Option MemoryState) (lo hi : Word) (rng : Rng)
    (current : select state = .ok (rng, selected)) (reversed : UInt64.ofBitVec hi < UInt64.ofBitVec lo) :
    invoke ⟨"p", "1", 0⟩ #[.i64 lo, .i64 hi] memory state =
      { result := .error GuestObjects.invalidValue, memory, state := selected } := by
  simp [invoke, operation, execute, draw, current, reversed, samplingError, Except.mapError,
    Bind.bind, Except.bind, Except.map]

theorem shuffle_wire (state selected : State) (memory : Option MemoryState) (wire : Word)
    (rng after : Rng) (entries : List GuestObjects.VectorEntry)
    (permuted : Array GuestObjects.VectorEntry)
    (found : GuestObjects.vectorEntries state.objects (GuestObjects.canonicalObjectWord wire) =
      .ok entries) (current : select state = .ok (rng, selected))
    (sampled : PrngSampling.shuffle drawLimit rng entries.toArray = .ok (permuted, after))
    (capacity : selected.objects.size < 2 ^ 31) :
    invoke ⟨"p", "2", 0⟩ #[.i64 wire] memory state =
      { result := .ok (some (.i64 (GuestObjects.reference selected.objects.size 75))), memory
        state := { selected with
          objects := selected.objects.push (.vector permuted.toList)
          frame := some after } } := by
  simp [invoke, operation, execute, found, draw, current, sampled, GuestObjects.alloc, capacity,
    GuestObjects.Object.tag, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure,
    Except.map]

end SorobanLean.Host.GuestPrng
