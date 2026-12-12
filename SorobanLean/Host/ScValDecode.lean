import SorobanLean.Host.SymbolCodec
import SorobanLean.ProofAudit

namespace SorobanLean.Host.ScValDecode
open XdrReader

/-! Canonical decoded ScVal subset. Depth counts value nodes along one
path. Exact error translation, XDR metering and guest object allocation
are left to the caller. The encoder equality also checks zero padding. -/

private def invalid {α : Type} : Reader α := fun _ => .error .invalidInput

private def blob : Reader ByteArray := do
  let size ← readU32
  let bytes ← takeBytes size
  let _ ← takeBytes (ScValEncode.paddingLength size)
  return bytes

private def address : Reader RuntimeVal := do
  match ← readU32 with
  | 0 =>
    if (← readU32) != 0 then invalid
    return .address (BitVec.ofNat 256 (← readBE 32))
  | 1 => return .contractAddress (BitVec.ofNat 256 (← readBE 32))
  | tag =>
    if tag != 2 && tag != 5 then invalid
    let id := BitVec.ofNat 64 (← readBE 8)
    let key := BitVec.ofNat 256 (← readBE 32)
    return if tag == 2 then .muxedAccount key id else .muxedContract key id

private def ordered : List (RuntimeVal × RuntimeVal) → Bool
  | (a,_) :: (b,v) :: tail =>
    ValueOrder.compareValues a b == .lt && ordered ((b,v) :: tail)
  | _ => true

private def many (n : Nat) (item : Reader α) : Reader (List α) := do
  let cursor ← get
  if cursor.offset + 4*n > cursor.bytes.size then invalid
  (List.range n).mapM fun _ => item

def parse : Nat → Reader RuntimeVal
  | 0 => fun _ => .error .exceededLimit
  | fuel + 1 => do
    match ← readU32 with
    | 0 =>
      let flag ← readU32
      if flag > 1 then invalid
      return .bool (flag == 1)
    | 1 => return .void
    | 2 =>
      let kind ← readU32
      let code ← readU32
      if kind > 9 || (kind != 0 && code > 9) then invalid
      return .error ⟨kind.toUInt32, code.toUInt32⟩
    | 3 => return .u32 (BitVec.ofNat 32 (← readU32))
    | 4 => return .i32 (BitVec.ofNat 32 (← readU32))
    | 5 => return .u64 (BitVec.ofNat 64 (← readBE 8))
    | 6 => return .i64 (BitVec.ofNat 64 (← readBE 8))
    | 7 => return .timepoint (BitVec.ofNat 64 (← readBE 8))
    | 8 => return .duration (BitVec.ofNat 64 (← readBE 8))
    | 9 => return .int128 .unsigned (BitVec.ofNat 128 (← readBE 16))
    | 10 => return .int128 .signed (BitVec.ofNat 128 (← readBE 16))
    | 11 => return .int256 .unsigned (BitVec.ofNat 256 (← readBE 32))
    | 12 => return .int256 .signed (BitVec.ofNat 256 (← readBE 32))
    | 13 => return .bytes (← blob)
    | 14 => return .string (← blob)
    | 15 =>
      let bytes ← blob
      match SymbolCodec.validateObject bytes with
      | .ok _ => return .symbol bytes
      | .error _ => invalid
    | 16 =>
      if (← readU32) != 1 then invalid
      return .vector (← many (← readU32) (parse fuel))
    | 17 =>
      if (← readU32) != 1 then invalid
      let entries ← many (← readU32) (do
        let key ← parse fuel
        let value ← parse fuel
        return (key, value))
      if !ordered entries then invalid
      return .map entries
    | 18 => address
    | 22 => return .executableTag (← blob)
    | _ => fun _ => .error .unsupportedType

def decode (depth : Nat) (bytes : ByteArray) : Except Error RuntimeVal :=
  match (parse depth).run ⟨bytes, 0⟩ with
  | .error e => .error e
  | .ok (v, cursor) =>
    if cursor.offset = bytes.size ∧ ScValEncode.encode v = bytes then .ok v
    else .error .invalidInput

theorem canonical {depth bytes v} (ok : decode depth bytes = .ok v) :
    ScValEncode.encode v = bytes := by
  unfold decode at ok
  split at ok
  · contradiction
  split at ok
  · cases ok
    exact (by assumption : _ ∧ _).2
  · contradiction

theorem u32_roundtrip (fuel : Nat) (x : BitVec 32) :
    decode (fuel + 1) (ScValEncode.encode (.u32 x)) = .ok (.u32 x) := by
  let tag := ScValEncode.writeU32 3
  let bytes := tag ++ ScValEncode.writeU32 x.toNat
  have wire : ScValEncode.encode (.u32 x) = bytes := by
    simp [ScValEncode.encode, ScValEncode.appendValue, ValueOrder.typeRank, bytes, tag]
  have first : (readU32.run ⟨bytes, 0⟩) = .ok (3, ⟨bytes, 4⟩) := by
    simpa [bytes, tag, ScValEncode.writeU32, readU32] using
      readBE_written ByteArray.empty (ScValEncode.writeU32 x.toNat) 4 3
  have second : (readU32.run ⟨bytes, 4⟩) = .ok (x.toNat, ⟨bytes, 8⟩) := by
    have fits : x.toNat < 256^4 := x.isLt
    simpa [bytes, tag, ScValEncode.writeU32, readU32, Nat.mod_eq_of_lt fits] using
      readBE_written tag ByteArray.empty 4 x.toNat
  have size : bytes.size = 8 := by simp [bytes, tag]
  unfold StateT.run at first second
  simp [decode, wire, parse, StateT.run, StateT.bind, first, second, Bind.bind, Except.bind,
    size, Pure.pure, StateT.pure, Except.pure]
end SorobanLean.Host.ScValDecode
#assert_module_standard_axioms
