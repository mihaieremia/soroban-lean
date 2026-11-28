import SorobanLean.Wasm.Syntax

namespace SorobanLean.Wasm.Binary

inductive Problem where
  | truncated
  | lebTooLong (width : Nat)
  | integerOutOfRange (width : Nat)
  | invalidUtf8
  | invalidHeader
  | trailingBytes
  | unexpectedElse
  | invalidSectionOrder (id : UInt8)
  | unsupportedSection (id : UInt8)
  | unsupportedOpcode (opcode : Nat)
  | invalid (reason : String)
  deriving DecidableEq, Repr

structure Error where
  offset : Nat
  problem : Problem
  deriving DecidableEq, Repr

structure Cursor where
  input : ByteArray
  offset : Nat
  limit : Nat

abbrev Reader (α : Type) := Cursor → Except Error (α × Cursor)

private def readerPure (value : α) : Reader α :=
  fun cursor => .ok (value, cursor)

private def readerBind (parser : Reader α) (next : α → Reader β) : Reader β := fun cursor => do
  let (value, after) ← parser cursor
  next value after

instance : Monad Reader where
  pure := readerPure
  bind := readerBind

private def fail (problem : Problem) : Reader α :=
  fun cursor => .error { offset := cursor.offset, problem }

private def ensure (condition : Prop) [Decidable condition] (problem : Problem) : Reader Unit :=
  if condition then pure () else fail problem

private def remaining : Reader Nat :=
  fun cursor => .ok (cursor.limit - cursor.offset, cursor)

def readByte : Reader UInt8 := fun cursor =>
  if h : cursor.offset < cursor.limit ∧ cursor.offset < cursor.input.size then
    .ok (cursor.input[cursor.offset]'h.2, { cursor with offset := cursor.offset + 1 })
  else .error { offset := cursor.offset, problem := .truncated }

theorem readByte_success {before after : Cursor} {byte : UInt8}
    (h : readByte before = .ok (byte, after)) :
    before.offset < before.limit ∧ before.offset < before.input.size ∧
      after.offset = before.offset + 1 ∧ after.limit = before.limit ∧ after.input = before.input := by
  unfold readByte at h
  split at h
  · next bounds =>
      injection h with pairEq
      cases pairEq
      exact ⟨bounds.1, bounds.2, rfl, rfl, rfl⟩
  · contradiction

private def readBytes (size : Nat) : Reader ByteArray := fun cursor =>
  let ending := cursor.offset + size
  if ending ≤ cursor.limit ∧ ending ≤ cursor.input.size then
    .ok (cursor.input.extract cursor.offset ending, { cursor with offset := ending })
  else .error { offset := cursor.offset, problem := .truncated }

private def bounded (size : Nat) (parser : Reader α) : Reader α := fun cursor => do
  let ending := cursor.offset + size
  if ending ≤ cursor.limit ∧ ending ≤ cursor.input.size then
    let (value, after) ← parser { cursor with limit := ending }
    if after.offset = ending then
      return (value, { after with limit := cursor.limit })
    else
      .error { offset := after.offset, problem := .trailingBytes }
  else
    .error { offset := cursor.offset, problem := .truncated }

private structure Leb where
  bits : Nat
  signBit : Bool
  radix : Nat

private def readLebTail (width : Nat) : Nat → Nat → Nat → Reader Leb
  | 0, _, _ => fail (.lebTooLong width)
  | count + 1, radix, accumulated => do
      let byte ← readByte
      let next := accumulated + (byte.toNat % 128) * radix
      if byte.toNat < 128 then
        return { bits := next, signBit := decide (64 ≤ byte.toNat), radix := radix * 128 }
      readLebTail width count (radix * 128) next

structure BoundedRead (before after : Cursor) (maxBytes : Nat) : Prop where
  advances : before.offset < after.offset
  widthBound : after.offset ≤ before.offset + maxBytes
  endBound : after.offset ≤ before.limit
  inputUnchanged : after.input = before.input
  limitUnchanged : after.limit = before.limit

private theorem readLebTail_success {width count radix accumulated : Nat}
    {before after : Cursor} {encoding : Leb}
    (h : readLebTail width count radix accumulated before = .ok (encoding, after)) :
    BoundedRead before after count := by
  induction count generalizing before after encoding radix accumulated with
  | zero => contradiction
  | succ count ih =>
      simp only [readLebTail] at h
      change readerBind _ _ _ = _ at h
      unfold readerBind at h
      cases hb : readByte before with
      | error err =>
          rw [hb] at h
          change Except.error err = Except.ok (encoding, after) at h
          contradiction
      | ok pair =>
          rcases pair with ⟨byte, cursor⟩
          obtain ⟨inside, _, advances, limit, input⟩ := readByte_success hb
          rw [hb] at h
          let next := accumulated + (byte.toNat % 128) * radix
          change (if byte.toNat < 128 then
            readerPure { bits := next, signBit := decide (64 ≤ byte.toNat), radix := radix * 128 }
            else readLebTail width count (radix * 128) next) cursor = _ at h
          split at h
          · change Except.ok (_, cursor) = Except.ok _ at h
            injection h with hp
            obtain rfl : cursor = after := congrArg Prod.snd hp
            exact ⟨by omega, by omega, by omega, input, limit⟩
          · have tail := ih h
            have tailAdvances := tail.advances
            have tailWidth := tail.widthBound
            refine ⟨by omega, by omega, ?_, tail.inputUnchanged.trans input, tail.limitUnchanged.trans limit⟩
            rw [← limit]
            exact tail.endBound

private def readChecked (width : Nat) (transform : Leb → α) (valid : α → Prop)
    [DecidablePred valid] : Reader α := do
  let encoding ← readLebTail width ((width + 6) / 7) 1 0
  let value := transform encoding
  if valid value then
    return value
  fail (.integerOutOfRange width)

private theorem readChecked_success {width : Nat} {transform : Leb → α}
    {valid : α → Prop} [DecidablePred valid] {before after : Cursor} {value : α}
    (h : readChecked width transform valid before = .ok (value, after)) :
    valid value ∧ BoundedRead before after ((width + 6) / 7) := by
  unfold readChecked at h
  change readerBind _ _ _ = _ at h
  unfold readerBind at h
  cases raw : readLebTail width ((width + 6) / 7) 1 0 before with
  | ok pair =>
      rcases pair with ⟨encoding, cursor⟩
      rw [raw] at h
      change (if valid (transform encoding) then readerPure (transform encoding)
        else fail (.integerOutOfRange width)) cursor = _ at h
      split at h
      · next bound =>
          change Except.ok (transform encoding, cursor) = Except.ok (value, after) at h
          injection h with pairEq
          cases pairEq
          exact ⟨bound, readLebTail_success raw⟩
      · contradiction
  | error err =>
      rw [raw] at h
      change Except.error err = Except.ok (value, after) at h
      contradiction

/-- Wasm permits padded LEB128 forms up to the width's maximum byte count. -/
def readUnsigned (width : Nat) : Reader Nat :=
  readChecked width Leb.bits (· < 2 ^ width)

private def signedValue (encoding : Leb) : Int :=
  (Int.ofNat encoding.bits) - if encoding.signBit then Int.ofNat encoding.radix else 0

def readSigned (width : Nat) : Reader Int :=
  let half : Int := 2 ^ (width - 1)
  readChecked width signedValue (fun value => -half ≤ value ∧ value < half)

theorem unsigned_success {width value : Nat} {before after : Cursor}
    (h : readUnsigned width before = .ok (value, after)) :
    value < 2 ^ width ∧ BoundedRead before after ((width + 6) / 7) :=
  readChecked_success (transform := Leb.bits) (valid := fun n => n < 2 ^ width) h

theorem signed_success {width : Nat} {value : Int} {before after : Cursor}
    (h : readSigned width before = .ok (value, after)) :
    (-((2 : Int) ^ (width - 1)) ≤ value ∧ value < (2 : Int) ^ (width - 1)) ∧
      BoundedRead before after ((width + 6) / 7) :=
  readChecked_success (transform := signedValue)
    (valid := fun n => -((2 : Int) ^ (width - 1)) ≤ n ∧ n < (2 : Int) ^ (width - 1)) h

private def u32 : Reader Nat := readUnsigned 32

private def name : Reader String := do
  let bytes ← readBytes (← u32)
  match String.fromUTF8? bytes with
  | some value => return value
  | none => fail .invalidUtf8

private def repeated (item : Reader α) : Nat → Array α → Reader (Array α)
  | 0, values => pure values
  | n + 1, values => do
      let value ← item
      repeated item n (values.push value)

private def vector (item : Reader α) : Reader (Array α) := do
  let size ← u32
  repeated item size #[]

private def valType : Reader ValType := do
  match ← readByte with
  | 0x7f => return .i32
  | 0x7e => return .i64
  | _ => fail (.invalid "expected i32 or i64 value type")

private def blockType : Reader (Option ValType) := do
  match ← readByte with
  | 0x40 => return none
  | 0x7f => return some .i32
  | 0x7e => return some .i64
  | _ => fail (.invalid "block type is outside the Soroban profile")

private def funcType : Reader FuncType := do
  ensure ((← readByte) = 0x60) (.invalid "expected function type")
  let params ← vector valType
  let results ← u32
  let result ← match results with
    | 0 => pure none
    | 1 => some <$> valType
    | _ => fail (.invalid "multiple function results are outside the Soroban profile")
  return { params, result }

private def funcImport : Reader Import := do
  let moduleName ← name
  let fieldName ← name
  ensure ((← readByte) = 0x00) (.invalid "only function imports are supported")
  let typeIndex ← u32
  return { moduleName, fieldName, typeIndex }

private def limits : Reader Limits := do
  let flag ← readByte
  ensure (flag = 0 ∨ flag = 1) (.invalid "unsupported limits flags")
  let min ← u32
  let max ← if flag = 1 then some <$> u32 else pure none
  if let some upper := max then
    ensure (min ≤ upper) (.invalid "minimum exceeds maximum")
  return { min, max }

private def memoryLimits : Reader Limits := do
  let bounds ← limits
  ensure (bounds.min ≤ 65536 ∧ bounds.max.getD bounds.min ≤ 65536)
    (.invalid "Wasm32 memory exceeds 65536 pages")
  return bounds

private def tableLimits : Reader Limits := do
  ensure ((← readByte) = 0x70) (.invalid "only funcref tables are supported")
  limits

private def optionalSingle (item : Reader α) (kind : String) : Reader (Option α) := do
  match ← u32 with
  | 0 => return none
  | 1 => some <$> item
  | _ => fail (.invalid s!"at most one {kind} is supported")

private def constant : Reader Value := do
  match ← readByte with
  | 0x41 => return .i32 (BitVec.ofInt 32 (← readSigned 32))
  | 0x42 => return .i64 (BitVec.ofInt 64 (← readSigned 64))
  | _ => fail (.invalid "expected integer constant expression")

private def initializer : Reader Value := do
  let value ← constant
  ensure ((← readByte) = 0x0b) (.invalid "constant expression did not end")
  return value

private def offsetExpression : Reader (BitVec 32) := do
  match ← initializer with
  | .i32 offset => return offset
  | .i64 _ => fail (.invalid "expected an i32 segment offset")

private def global : Reader Global := do
  let type ← valType
  let mutability ← readByte
  ensure (mutability = 0 ∨ mutability = 1) (.invalid "invalid global mutability")
  let init ← initializer
  ensure (init.type = type) (.invalid "global initializer type does not match")
  return { init, mutable := mutability == 1 }

private def exported : Reader Export := do
  let exportName ← name
  let kind : ExportKind ← match ← readByte with
    | 0 => pure .func
    | 1 => pure .table
    | 2 => pure .memory
    | 3 => pure .global
    | _ => fail (.invalid "unknown export kind")
  let index ← u32
  return { name := exportName, kind, index }

private def zeroIndex (kind : String) : Reader Unit := do
  ensure ((← u32) = 0) (.invalid s!"expected {kind} index zero")

private def reservedZero : Reader Unit := do
  ensure ((← readByte) = 0) (.invalid "expected reserved zero byte")

private def dataSegment : Reader DataSegment := do
  match ← u32 with
  | 0 => return .active (← offsetExpression) (← readBytes (← u32))
  | 1 => return .passive (← readBytes (← u32))
  | 2 =>
      zeroIndex "memory"
      return .active (← offsetExpression) (← readBytes (← u32))
  | _ => fail (.invalid "unsupported data segment flags")

private def elementSegment : Reader ElementSegment := do
  match ← u32 with
  | 0 => return .active (← offsetExpression) (← vector u32)
  | 1 =>
      reservedZero
      return .passive (← vector u32)
  | 2 =>
      zeroIndex "table"
      let offset ← offsetExpression
      reservedZero
      return .active offset (← vector u32)
  | 3 =>
      reservedZero
      return .declarative (← vector u32)
  | _ => fail (.invalid "unsupported element segment flags")

private def relOps : Array Integer.RelOp :=
  #[.eq, .ne, .ltS, .ltU, .gtS, .gtU, .leS, .leU, .geS, .geU]

private def binOps : Array Integer.BinOp :=
  #[.add, .sub, .mul, .divS, .divU, .remS, .remU, .and, .or, .xor, .shl, .shrS, .shrU, .rotl, .rotr]

private def unOps : Array Integer.UnOp := #[.clz, .ctz, .popcnt]

private def lookupOpcode (table : Array α) (width : ValType) (base opcode : Nat)
    (make : ValType → α → Numeric) : Option Numeric :=
  if base ≤ opcode then table[opcode - base]?.map (make width) else none

private def numeric (opcode : Nat) : Option Numeric :=
  match opcode with
  | 0x45 => some (.eqz .i32)
  | 0x50 => some (.eqz .i64)
  | 0xa7 => some .wrapI64
  | 0xac => some (.extendI32 true)
  | 0xad => some (.extendI32 false)
  | 0xc0 => some (.signExtend .i32 8)
  | 0xc1 => some (.signExtend .i32 16)
  | 0xc2 => some (.signExtend .i64 8)
  | 0xc3 => some (.signExtend .i64 16)
  | 0xc4 => some (.signExtend .i64 32)
  | _ =>
      (lookupOpcode relOps .i32 0x46 opcode .rel) <|>
      (lookupOpcode relOps .i64 0x51 opcode .rel) <|>
      (lookupOpcode unOps .i32 0x67 opcode .un) <|>
      (lookupOpcode unOps .i64 0x79 opcode .un) <|>
      (lookupOpcode binOps .i32 0x6a opcode .bin) <|>
      (lookupOpcode binOps .i64 0x7c opcode .bin)

private def memarg (maxAlign : Nat) : Reader (Nat × BitVec 32) := do
  let align ← u32
  ensure (align ≤ maxAlign) (.invalid "memory alignment exceeds natural alignment")
  return (align, BitVec.ofNat 32 (← u32))

private def loadInstruction (width : ValType) (count : Nat) (signed : Bool)
    (maxAlign : Nat) : Reader Instr := do
  let (align, offset) ← memarg maxAlign
  return .memory (.load width count signed align offset)

private def storeInstruction (width : ValType) (count maxAlign : Nat) : Reader Instr := do
  let (align, offset) ← memarg maxAlign
  return .memory (.store width count align offset)

private def bulkInstruction : Reader Instr := do
  match ← u32 with
  | 8 =>
      let segment ← u32
      zeroIndex "memory"
      return .memory (.init segment)
  | 9 => return .memory (.dataDrop (← u32))
  | 10 =>
      zeroIndex "memory"
      zeroIndex "memory"
      return .memory .copy
  | 11 =>
      zeroIndex "memory"
      return .memory .fill
  | 12 =>
      let segment ← u32
      zeroIndex "table"
      return .tableInit segment
  | 13 => return .elemDrop (← u32)
  | 14 =>
      zeroIndex "table"
      zeroIndex "table"
      return .tableCopy
  | opcode => fail (.unsupportedOpcode (0xfc00 + opcode))

private def simpleInstruction (opcode : UInt8) : Reader Instr := do
  match opcode with
  | 0x00 => return .unreachable
  | 0x01 => return .nop
  | 0x0c => return .br (← u32)
  | 0x0d => return .brIf (← u32)
  | 0x0e => return .brTable (← vector u32) (← u32)
  | 0x0f => return .ret
  | 0x10 => return .call (← u32)
  | 0x11 =>
      let index ← u32
      reservedZero
      return .callIndirect index
  | 0x1a => return .drop
  | 0x1b => return .select
  | 0x20 => return .localGet (← u32)
  | 0x21 => return .localSet (← u32)
  | 0x22 => return .localTee (← u32)
  | 0x23 => return .globalGet (← u32)
  | 0x24 => return .globalSet (← u32)
  | 0x28 => loadInstruction .i32 4 false 2
  | 0x29 => loadInstruction .i64 8 false 3
  | 0x2c => loadInstruction .i32 1 true 0
  | 0x2d => loadInstruction .i32 1 false 0
  | 0x2e => loadInstruction .i32 2 true 1
  | 0x2f => loadInstruction .i32 2 false 1
  | 0x30 => loadInstruction .i64 1 true 0
  | 0x31 => loadInstruction .i64 1 false 0
  | 0x32 => loadInstruction .i64 2 true 1
  | 0x33 => loadInstruction .i64 2 false 1
  | 0x34 => loadInstruction .i64 4 true 2
  | 0x35 => loadInstruction .i64 4 false 2
  | 0x36 => storeInstruction .i32 4 2
  | 0x37 => storeInstruction .i64 8 3
  | 0x3a => storeInstruction .i32 1 0
  | 0x3b => storeInstruction .i32 2 1
  | 0x3c => storeInstruction .i64 1 0
  | 0x3d => storeInstruction .i64 2 1
  | 0x3e => storeInstruction .i64 4 2
  | 0x3f =>
      reservedZero
      return .memory .size
  | 0x40 =>
      reservedZero
      return .memory .grow
  | 0x41 => return .const (.i32 (BitVec.ofInt 32 (← readSigned 32)))
  | 0x42 => return .const (.i64 (BitVec.ofInt 64 (← readSigned 64)))
  | 0xfc => bulkInstruction
  | _ =>
      match numeric opcode.toNat with
      | some op => return .numeric op
      | none => fail (.unsupportedOpcode opcode.toNat)

private inductive Terminator where
  | end_
  | else_
  deriving DecidableEq

/-- The remaining byte count bounds both instruction count and control nesting. -/
private def instructions : Nat → List Instr → Reader (List Instr × Terminator)
  | 0, _ => fail .truncated
  | fuel + 1, reversed => do
      match ← readByte with
      | 0x0b => return (reversed.reverse, .end_)
      | 0x05 => return (reversed.reverse, .else_)
      | 0x02 =>
          let result ← blockType
          let (body, ending) ← instructions fuel []
          ensure (ending = .end_) .unexpectedElse
          instructions fuel (.block result body :: reversed)
      | 0x03 =>
          let result ← blockType
          let (body, ending) ← instructions fuel []
          ensure (ending = .end_) .unexpectedElse
          instructions fuel (.loop result body :: reversed)
      | 0x04 =>
          let result ← blockType
          let (thenBody, ending) ← instructions fuel []
          let elseBody ← if ending = .else_ then do
            let (body, elseEnding) ← instructions fuel []
            ensure (elseEnding = .end_) .unexpectedElse
            pure body
          else pure []
          instructions fuel (.ite result thenBody elseBody :: reversed)
      | opcode =>
          let instruction ← simpleInstruction opcode
          instructions fuel (instruction :: reversed)

theorem instructions_stop_at_else (fuel : Nat) (reversed : List Instr)
    (before after : Cursor) (byte : readByte before = .ok (0x05, after)) :
    instructions (fuel + 1) reversed before = .ok ((reversed.reverse, .else_), after) := by
  rw [instructions]
  change readerBind readByte _ before = _
  simp only [readerBind, byte] <;> rfl

private structure Code where
  locals : Array (Nat × ValType)
  body : List Instr

private def code : Reader Code := do
  let size ← u32
  bounded size do
    let locals ← vector (do return (← u32, ← valType))
    let (body, ending) ← instructions (← remaining) []
    ensure (ending = .end_) .unexpectedElse
    return { locals, body }

private structure Sections where
  wasm : Module := {}
  typeIndices : Array Nat := #[]
  codes : Array Code := #[]
  rank : Nat := 0

private def readSection (id : UInt8) (sections : Sections) : Reader Sections := do
  let wasm := sections.wasm
  match id with
  | 0 =>
      let sectionName ← name
      let contents ← readBytes (← remaining)
      return { sections with wasm := { wasm with custom := wasm.custom.push (sectionName, contents) } }
  | 1 => return { sections with wasm := { wasm with types := ← vector funcType } }
  | 2 => return { sections with wasm := { wasm with imports := ← vector funcImport } }
  | 3 => return { sections with typeIndices := ← vector u32 }
  | 4 => return { sections with wasm := { wasm with table := ← optionalSingle tableLimits "table" } }
  | 5 => return { sections with wasm := { wasm with memory := ← optionalSingle memoryLimits "memory" } }
  | 6 => return { sections with wasm := { wasm with globals := ← vector global } }
  | 7 => return { sections with wasm := { wasm with exports := ← vector exported } }
  | 9 => return { sections with wasm := { wasm with elements := ← vector elementSegment } }
  | 10 => return { sections with codes := ← vector code }
  | 11 => return { sections with wasm := { wasm with data := ← vector dataSegment } }
  | 12 => return { sections with wasm := { wasm with dataCount := some (← u32) } }
  | _ => fail (.unsupportedSection id)

private def sectionRank (id : UInt8) : Nat :=
  match id with
  | 12 => 10
  | 10 => 11
  | 11 => 12
  | _ => id.toNat

private def readSections : Nat → Sections → Reader Sections
  | 0, sections => do
      ensure ((← remaining) = 0) .truncated
      return sections
  | fuel + 1, sections => do
      if (← remaining) = 0 then return sections
      let id ← readByte
      let rank := sectionRank id
      ensure (id = 0 ∨ sections.rank < rank) (.invalidSectionOrder id)
      let size ← u32
      let parsed ← bounded size (readSection id sections)
      let parsed := if id = 0 then parsed else { parsed with rank }
      readSections fuel parsed

private def finishModule (sections : Sections) : Reader Module := do
  let wasm := sections.wasm
  ensure (sections.typeIndices.size = sections.codes.size)
    (.invalid "function and code section counts differ")
  if let some count := wasm.dataCount then
    ensure (count = wasm.data.size) (.invalid "data count and data section counts differ")
  let functions := (sections.typeIndices.zip sections.codes).map fun (typeIndex, code) =>
    { typeIndex, locals := code.locals, body := code.body : Function }
  return { wasm with functions }

/-- Decode the supported Soroban Wasm binary forms. Type validation, import
    linking, and contract metadata checks remain separate from decoding. -/
def decode (bytes : ByteArray) : Except Error Module :=
  let parser : Reader Module := do
    let header ← readBytes 8
    ensure (header = ByteArray.mk #[0x00, 0x61, 0x73, 0x6d, 0x01, 0, 0, 0]) .invalidHeader
    finishModule (← readSections (← remaining) {})
  (parser { input := bytes, offset := 0, limit := bytes.size }).map Prod.fst

end SorobanLean.Wasm.Binary
