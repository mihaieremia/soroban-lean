import SorobanLean.Host.Guest
import SorobanLean.Host.Prng
import SorobanLean.Host.ScValDecode
import SorobanLean.Host.ScalarObjects
import SorobanLean.SDK.Bytes
import SorobanLean.SDK.StorageCodecs

/-!
Protocol 30 SDK operations on decoded values. Callers supply admitted values,
the active frame's PRNG, and guest linear memory. Object-table admission,
resource charges and trap recovery are outside these projections.
-/
namespace SorobanLean.SDK.Environment
open SorobanLean.Host StorageCodecs

/-- Distinguish invalid wire data from a decoded value of the wrong SDK type. -/
inductive ConversionError where
  | xdr (error : XdrReader.Error)
  | value (error : HostError)

def to_xdr (codec : ValCodec α) (value : α) : ByteArray :=
  ScValEncode.encode (codec.encode value)

def from_xdr (codec : ValCodec α) (depth : Nat) (bytes : ByteArray) :
    Except ConversionError α := do
  let raw ← (ScValDecode.decode depth bytes).mapError ConversionError.xdr
  (codec.decode raw).mapError ConversionError.value

/-- The SDK type conversion introduces no extra wire assumption. -/
theorem from_xdr_roundtrip (codec : ValCodec α) (value : α) (depth : Nat)
    (wire : ScValDecode.decode depth (to_xdr codec value) = .ok (codec.encode value)) :
    from_xdr codec depth (to_xdr codec value) = .ok value := by
  simp [from_xdr, wire, Except.mapError, Bind.bind, Except.bind, codec.roundtrip]

theorem u32_from_xdr (n : UInt32) (extra : Nat) :
    from_xdr ValCodec.u32 (extra + 1) (to_xdr ValCodec.u32 n) = .ok n :=
  from_xdr_roundtrip _ _ _ (ScValDecode.u32_roundtrip extra n.toBitVec)

/-- Runtime conversions through the decoded numeric object API. -/
def i64Object : ValCodec ScalarObjects.I64Object :=
  ValCodec.mkOfRoundtrip
    (fun obj => .i64 (ScalarObjects.obj_to_i64 obj).toBitVec)
    (fun
      | .i64 bits => .ok (ScalarObjects.obj_from_i64 (Int64.ofBitVec bits))
      | _ => .error .unexpectedType)
    (fun _ => rfl)

def u64Object : ValCodec ScalarObjects.U64Object :=
  ValCodec.u64.iso ScalarObjects.obj_from_u64 ScalarObjects.obj_to_u64 (fun _ => rfl)

def i128Pieces : ValCodec (Int64 × UInt64) :=
  ValCodec.i128Bits.iso
    (fun bits => (Int64.ofBitVec (ScalarCodec.obj_to_i128_hi64 bits),
      UInt64.ofBitVec (ScalarCodec.obj_to_i128_lo64 bits)))
    (fun p => ScalarCodec.obj_from_i128_pieces p.1.toBitVec p.2.toBitVec)
    (by intro p; simp)

def u128Pieces : ValCodec (UInt64 × UInt64) :=
  ValCodec.u128Bits.iso
    (fun bits => (UInt64.ofBitVec (ScalarCodec.obj_to_u128_hi64 bits),
      UInt64.ofBitVec (ScalarCodec.obj_to_u128_lo64 bits)))
    (fun p => ScalarCodec.obj_from_u128_pieces p.1.toBitVec p.2.toBitVec)
    (by intro p; simp)

theorem i128_signed_value (hi : Int64) (lo : UInt64) :
    ∃ bits, i128Pieces.encode (hi, lo) = .int128 .signed bits ∧
      bits.toInt = 2^64 * hi.toInt + lo.toNat :=
  ⟨_, rfl, (ScalarObjects.signed_limbs hi lo).2.2⟩

namespace Symbol

abbrev Repr := SymbolCodec.Representation
def new (name : String) : Except HostError Repr := SymbolCodec.encode name.toUTF8

def to_bytes : Repr → Except HostError ByteArray
  | .small word => SymbolCodec.decodeSmall word
  | .object bytes => SymbolCodec.validateObject bytes

theorem new_roundtrip {name : String} {sym : Repr} (ok : new name = .ok sym) :
    to_bytes sym = .ok name.toUTF8 := by
  unfold new SymbolCodec.encode at ok
  split at ok
  · cases h : SymbolCodec.encodeSmall name.toUTF8 with
    | error _ => simp only [h, Except.map, reduceCtorEq] at ok
    | ok word =>
      simp only [h, Except.map, Except.ok.injEq] at ok
      cases ok
      exact SymbolCodec.decode_encode_small h
  · cases h : SymbolCodec.validateObject name.toUTF8 with
    | error _ => simp only [h, Except.map, reduceCtorEq] at ok
    | ok bytes =>
      simp only [h, Except.map, Except.ok.injEq] at ok
      cases ok
      obtain ⟨rfl, _⟩ := SymbolCodec.validate_object_ok h
      exact h

end Symbol

/-- Linear memory and the local random stream are disjoint mutable resources. -/
structure Frame where
  memory : ByteArray
  random : Host.Prng.State

namespace Frame

def string_from_slice (frame : Frame) (start len : UInt32) : Except HostError RuntimeVal :=
  (Guest.stringNew frame.memory start len).map Guest.bytesToString

def symbol_from_slice (frame : Frame) (start len : UInt32) : Except HostError RuntimeVal :=
  (Guest.symbolNew frame.memory start len).map RuntimeVal.symbol

def bytes_from_slice (frame : Frame) (start len : UInt32) : Except HostError ByteArray :=
  Guest.bytesNew frame.memory start len

def bytes_copy_from_slice (frame : Frame) (bytes : ByteArray) (dst src len : UInt32) :=
  Guest.copyFrom frame.memory bytes dst src len

inductive CopyError where
  | bytes (error : Bytes.Error)
  | memory (error : HostError)

/-- Copy the whole SDK object into a same-length mutable guest slice. -/
def copy_into_slice (frame : Frame) (obj : ByteArray) (dst len : UInt32) :
    Except CopyError Frame := do
  let bytes ← (Bytes.copy_into_slice obj len.toNat).mapError CopyError.bytes
  let mem ← (Guest.copyTo frame.memory bytes 0 dst len).mapError CopyError.memory
  return {frame with memory := mem}

theorem copy_into_slice_spec {frame next : Frame} {obj : ByteArray} {dst len : UInt32}
    (fits : obj.size < 2^32) (ok : frame.copy_into_slice obj dst len = .ok next) :
    next.random = frame.random ∧ next.memory.size = frame.memory.size ∧
    obj.size = len.toNat ∧ ∀ i, i < obj.size → next.memory.data[dst.toNat+i]? = obj.data[i]? := by
  unfold copy_into_slice at ok
  rw [Bytes.copy_into_slice_spec obj _ fits] at ok
  split at ok
  case isFalse => contradiction
  next size =>
    cases h : Guest.copyTo frame.memory obj 0 dst len with
    | error _ => simp [h, Bind.bind, Except.bind, Except.mapError] at ok
    | ok mem =>
      simp [h, Bind.bind, Except.bind, Except.mapError, Pure.pure, Except.pure] at ok
      cases ok
      refine ⟨rfl, Guest.copyTo_size h, size, ?_⟩
      unfold Guest.copyTo at h
      dsimp only at h
      repeat' first | contradiction | split at h
      cases h
      simp only [UInt32.toNat_zero, Nat.zero_add, ← size, ByteArray.extract_zero_size]
      exact fun _ => Host.Bytes.replace_slice_byte _ _

def seed (frame : Frame) (seedBytes : ByteArray) : Except HostError Frame :=
  (Host.Prng.reseed seedBytes).map fun stream => {frame with random := stream}

theorem seed_spec {frame next : Frame} {bytes : ByteArray} (ok : frame.seed bytes = .ok next) :
    bytes.size = 32 ∧ next.memory = frame.memory ∧ next.random.position = 0 := by
  unfold seed Host.Prng.reseed at ok
  split at ok
  · cases ok
    exact ⟨by assumption, rfl, rfl⟩
  · contradiction

def gen_len (frame : Frame) (len : UInt32) : ByteArray × Frame :=
  let (bytes, stream) := Host.Prng.bytesNew frame.random len
  (bytes, {frame with random := stream})

def gen_bytesN (frame : Frame) (len : UInt32) : BytesN len.toNat × Frame :=
  let result := frame.gen_len len
  (⟨result.1, Host.Prng.size frame.random len, len.toNat_lt⟩, result.2)

/-- A rejection sampler can run out of model fuel. This is separate from
a host error and from the SDK's checked bound arithmetic. -/
inductive RangeError where
  | boundOverflow
  | host (error : HostError)

inductive Bound where
  | unbounded
  | included (n : UInt64)
  | excluded (n : UInt64)

private def maxU64 : UInt64 := 18446744073709551615

def Bound.start : Bound → Except RangeError UInt64
  | .unbounded => .ok 0
  | .included n => .ok n
  | .excluded n => if n = maxU64 then .error .boundOverflow else .ok (n+1)

def Bound.stop : Bound → Except RangeError UInt64
  | .unbounded => .ok maxU64
  | .included n => .ok n
  | .excluded n => if n = 0 then .error .boundOverflow else .ok (n-1)

def gen_range (frame : Frame) (lo hi : Bound) (fuel : Nat) :
    Except RangeError (Option (UInt64 × Frame)) := do
  let low ← lo.start
  let high ← hi.stop
  let draw ← (Host.Prng.inclusive frame.random low high fuel).mapError RangeError.host
  return draw.map fun (n, stream) => (n, {frame with random := stream})

def gen_u64 (frame : Frame) (fuel : Nat) :=
  frame.gen_range .unbounded .unbounded fuel

def shuffle (frame : Frame) (xs : Array α) (fuel : Nat) : Option (Array α × Frame) :=
  (Host.Prng.shuffle frame.random xs fuel).map fun (ys, stream) => (ys, {frame with random := stream})

theorem gen_range_spec {frame next : Frame} {lo hi : Bound} {low high n : UInt64} {fuel : Nat}
    (a : lo.start = .ok low) (b : hi.stop = .ok high)
    (ok : frame.gen_range lo hi fuel = .ok (some (n, next))) :
    next.memory = frame.memory ∧ low ≤ n ∧ n ≤ high := by
  unfold gen_range at ok
  rw [a, b] at ok
  cases h : Host.Prng.inclusive frame.random low high fuel with
  | error _ => simp [h, Bind.bind, Except.bind, Except.mapError] at ok
  | ok r =>
    cases r with
    | none => simp [h, Bind.bind, Except.bind, Except.mapError, Pure.pure, Except.pure] at ok
    | some p =>
      obtain ⟨v, t⟩ := p
      simp [h, Bind.bind, Except.bind, Except.mapError, Pure.pure, Except.pure] at ok
      obtain ⟨rfl,rfl⟩ := ok
      exact ⟨rfl, Host.Prng.inclusive_bounds h⟩

theorem gen_range_half_open {frame next : Frame} {lo hi n : UInt64} {fuel : Nat}
    (ok : frame.gen_range (.included lo) (.excluded hi) fuel = .ok (some (n, next))) :
    next.memory = frame.memory ∧ lo ≤ n ∧ n < hi := by
  by_cases zero : hi = 0
  · subst hi
    contradiction
  · obtain ⟨mem, lower, upper⟩ := gen_range_spec (low := lo) (high := hi-1) rfl
      (by simp [Bound.stop, zero]) ok
    have pos : 1 ≤ hi.toNat := Nat.pos_of_ne_zero (fun eq => zero (UInt64.toNat_inj.mp eq))
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le hi 1 (UInt64.le_iff_toNat_le.mpr pos),
      UInt64.toNat_one] at upper
    exact ⟨mem, lower, UInt64.lt_iff_toNat_lt.mpr (by omega)⟩

theorem generated_sizes (frame : Frame) (a b : UInt32) :
    let (x, middle) := frame.gen_len a
    let (y, final) := middle.gen_len b
    x.size = a.toNat ∧ y.size = b.toNat ∧ final.memory = frame.memory ∧
      final.random.position = frame.random.position + (a.toNat + 3) / 4 + (b.toNat + 3) / 4 :=
  ⟨Host.Prng.size _ _, Host.Prng.size _ _, rfl, rfl⟩

end Frame
end SorobanLean.SDK.Environment
#assert_module_standard_axioms
