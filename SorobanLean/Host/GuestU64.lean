import SorobanLean.Wasm.VM
import SorobanLean.Host.Value

namespace SorobanLean.Host.GuestU64

open SorobanLean.Wasm

/-! U64 projection of the Protocol 30 guest ABI.
The object table records decoded values in relative handle order.
CPU budget, absolute handles, host diagnostics, and non-U64 objects are outside this projection.
`i/_` (`obj_from_u64`) always allocates an object, including when the value fits
in 56 bits. That matches the host's `add_host_object` wrapper. `encode` and
`decode` are the separate small-`Val` codec. `i/0` (`obj_to_u64`) reads an
object and rejects an inline tag. -/

abbrev Table := Array (BitVec 64)

def smallMaxExclusive : Nat := 2^56

def encodeInline (value : BitVec 64) : BitVec 64 :=
  SorobanLean.Host.Value.pack (value.setWidth 56) 6

def encodeReference (index : Nat) : BitVec 64 :=
  SorobanLean.Host.Value.packFields (BitVec.ofNat 32 (2 * index)) 0 64

def objectAt (table : Table) (i : Nat) : Except Trap (BitVec 64) :=
  match table[i]? with
  | some value => .ok value
  | none => .error (.hostError 8 2)

def readReference (table : Table) (token : BitVec 64) : Except Trap (BitVec 64) :=
  let handle := token.toNat / 2^32
  if token.toNat % 2^32 = 64 ∧ handle % 2 = 0 then
    objectAt table (handle / 2)
  else .error (.hostError 8 2)

def decode (table : Table) (token : BitVec 64) : Except Trap (BitVec 64) :=
  if token.toNat % 256 = 6 then .ok (BitVec.ofNat 64 (token.toNat / 256))
  else readReference table token

def alloc (table : Table) (value : BitVec 64) : Except Trap (BitVec 64 × Table) :=
  if table.size < 2^31 then .ok (encodeReference table.size, table.push value)
  else .error .resourceLimit

def encode (table : Table) (value : BitVec 64) : Except Trap (BitVec 64 × Table) :=
  if value.toNat < smallMaxExclusive then .ok (encodeInline value, table)
  else alloc table value

private inductive Operation where
  | read
  | allocate

private def operation (imported : Import) : Option Operation :=
  match imported.moduleName, imported.fieldName with
  | "i", "0" => some .read
  | "i", "_" => some .allocate
  | _, _ => none

def link (module : Module) : Except Trap Unit := do
  for imported in module.imports do
    if (operation imported).isNone then throw .unsupportedImport
    let some signature := module.types[imported.typeIndex]? | throw .badIndex
    if signature.params != #[.i64] || signature.result != some .i64 then throw .typeMismatch

def invoke : VM.Host Table := fun imported args memory table =>
  match operation imported, args.toList with
  | some .read, [.i64 input] =>
    { result := (readReference table input).map (some ∘ Value.i64), memory, state := table }
  | some .allocate, [.i64 input] =>
    match alloc table input with
    | .error error => { result := .error error, memory, state := table }
    | .ok (value, state) => { result := .ok (some (.i64 value)), memory, state }
  | _, _ => { result := .error .unsupportedImport, memory, state := table }

private theorem inline_nat (value : BitVec 64) (fits : value.toNat < smallMaxExclusive) :
    (encodeInline value).toNat = 256 * value.toNat + 6 := by
  unfold smallMaxExclusive at fits
  rw [encodeInline, SorobanLean.Host.Value.pack_nat, BitVec.toNat_setWidth, Nat.mod_eq_of_lt fits]
  change value.toNat * 256 + 6 = _
  omega

theorem decode_inline (table : Table) (value : BitVec 64)
    (fits : value.toNat < smallMaxExclusive) :
    decode table (encodeInline value) = .ok value := by
  unfold decode
  rw [inline_nat value fits]
  have tag : (256 * value.toNat + 6) % 256 = 6 := by omega
  have body : (256 * value.toNat + 6) / 256 = value.toNat := by omega
  simp only [tag, ite_true, body, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem reference_nat (i : Nat) (fits : i < 2^31) :
    (encodeReference i).toNat = 2^32 * (2 * i) + 64 := by
  rw [encodeReference, SorobanLean.Host.Value.packFields_nat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 2 * i < 2^32)]
  change 2 * i * 2^32 + 0 + 64 = _
  omega

theorem read_reference (table : Table) (i : Nat) (fits : i < 2^31) :
    readReference table (encodeReference i) =
      objectAt table i := by
  unfold readReference
  rw [reference_nat i fits]
  have handle : (2^32 * (2 * i) + 64) / 2^32 = 2 * i := by omega
  have tag : (2^32 * (2 * i) + 64) % 2^32 = 64 := by omega
  have relative : (2 * i) % 2 = 0 := by omega
  have idx : (2 * i) / 2 = i := by omega
  simp only [tag, handle, relative, idx, true_and, ite_true]

theorem decode_reference (table : Table) (i : Nat) (fits : i < 2^31) :
    decode table (encodeReference i) =
      objectAt table i := by
  have tag : (encodeReference i).toNat % 256 ≠ 6 := by
    rw [reference_nat i fits]
    omega
  simp only [decode, ite_eq_right tag, read_reference table i fits]

theorem allocated_roundtrip (table : Table) (value : BitVec 64)
    (capacity : table.size < 2^31) :
    readReference (table.push value) (encodeReference table.size) = .ok value := by
  rw [read_reference _ _ capacity]
  simp [objectAt]

theorem encoded_roundtrip {table updated : Table} {value token : BitVec 64}
    (success : encode table value = .ok (token, updated)) : decode updated token = .ok value := by
  unfold encode at success
  split at success
  · next fits =>
    cases success
    exact decode_inline _ _ fits
  · unfold alloc at success
    split at success
    · next fits =>
      cases success
      rw [decode_reference _ _ fits]
      simp [objectAt]
    · contradiction

theorem obj_from_u64_roundtrip (table : Table) (memory : Option MemoryState)
    (value : BitVec 64) (capacity : table.size < 2^31) :
    let created := invoke ⟨"i", "_", 0⟩ #[.i64 value] memory table
    created.result = .ok (some (.i64 (encodeReference table.size))) ∧
    created.memory = memory ∧
    created.state = table.push value ∧
    (invoke ⟨"i", "0", 0⟩ #[.i64 (encodeReference table.size)] memory created.state).result =
      .ok (some (.i64 value)) := by
  simp [invoke, operation, alloc, capacity, allocated_roundtrip table value capacity, Except.map]

theorem obj_to_u64_reads_reference (table : Table) (memory : Option MemoryState)
    (i : Nat) (capacity : i < 2^31) :
    let reply := invoke ⟨"i", "0", 0⟩ #[.i64 (encodeReference i)] memory table
    reply.result = (objectAt table i).map (some ∘ Value.i64) ∧
      reply.memory = memory ∧ reply.state = table := by
  simp [invoke, operation, read_reference table i capacity]

/-- `obj_from_u64` allocates a fresh object for every value, including one that fits inline. -/
theorem obj_from_u64_allocates (table : Table) (memory : Option MemoryState)
    (value : BitVec 64) (capacity : table.size < 2^31) :
    let created := invoke ⟨"i", "_", 0⟩ #[.i64 value] memory table
    created.result = .ok (some (.i64 (encodeReference table.size))) ∧
      created.memory = memory ∧ created.state = table.push value := by
  simp [invoke, operation, alloc, capacity]

theorem encode_reference_ne_inline (value : BitVec 64) (index : Nat)
    (indexFits : index < 2^31) (small : value.toNat < smallMaxExclusive) :
    encodeReference index ≠ encodeInline value := by
  intro same
  have bits := congrArg BitVec.toNat same
  rw [reference_nat index indexFits, inline_nat value small] at bits
  omega

theorem obj_from_u64_small_is_object (table : Table) (memory : Option MemoryState)
    (value : BitVec 64) (capacity : table.size < 2^31) (small : value.toNat < smallMaxExclusive) :
    let created := invoke ⟨"i", "_", 0⟩ #[.i64 value] memory table
    created.result = .ok (some (.i64 (encodeReference table.size))) ∧
      created.result ≠ .ok (some (.i64 (encodeInline value))) := by
  refine ⟨(obj_from_u64_allocates table memory value capacity).1, ?_⟩
  intro inline
  have created := (obj_from_u64_allocates table memory value capacity).1
  rw [created] at inline
  exact encode_reference_ne_inline value table.size capacity small (by simpa using inline)

/-- `obj_to_u64` agrees with `decode` on every token that is not a small inline value. -/
theorem obj_to_u64_vm (table : Table) (memory : Option MemoryState) (token : BitVec 64)
    (objectTag : token.toNat % 256 ≠ 6) :
    let reply := invoke ⟨"i", "0", 0⟩ #[.i64 token] memory table
    reply.result = (decode table token).map (some ∘ Value.i64) ∧
      reply.memory = memory ∧ reply.state = table := by
  simp [invoke, operation, decode, objectTag, Except.map]

/-- An inline `U64Val` is not an object. `obj_to_u64` rejects it. -/
theorem obj_to_u64_rejects_inline (table : Table) (memory : Option MemoryState)
    (value : BitVec 64) (small : value.toNat < smallMaxExclusive) :
    (invoke ⟨"i", "0", 0⟩ #[.i64 (encodeInline value)] memory table).result =
      .error (.hostError 8 2) := by
  have tag : (encodeInline value).toNat % 2^32 ≠ 64 := by
    rw [inline_nat value small]
    omega
  simp [invoke, operation, readReference, tag, Except.map]

def runExport (module : Module) (name : String) (args : Array (BitVec 64))
    (fuel : Nat := 10000) : Except Trap (BitVec 64) := do
  link module
  let mut table := #[]
  let mut argv := #[]
  for arg in args do
    let (wire, updated) ← encode table arg
    table := updated
    argv := argv.push (.i64 wire)
  let (result, finalTable) ← VM.runExport module invoke table name argv fuel
  let some (.i64 wire) := result | throw .typeMismatch
  decode finalTable wire

end SorobanLean.Host.GuestU64
