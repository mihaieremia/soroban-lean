import SorobanLean.Host.GuestAbi
import SorobanLean.SDK.Bytes
import SorobanLean.SDK.Int256
import SorobanLean.SDK.StorageCodecs

/-!
Protocol 30 scalar conversions on admitted values. See env-common 30.0.0
convert.rs and error.rs, SDK 30.0.0 num.rs and bytes.rs. RuntimeVal already
resolves small and object representations. ConversionError projects to
Value/UnexpectedType. Allocation, budget and VM traps are separate effects.
-/

namespace SorobanLean.SDK.StorageCodecs
open SorobanLean.Host

namespace ValCodec

def i32 : ValCodec Int32 :=
  mkOfRoundtrip (fun x => .i32 x.toBitVec)
    (fun
      | .i32 bits => .ok (Int32.ofBitVec bits)
      | _ => .error .unexpectedType)
    (fun _ => rfl)

def i64 : ValCodec Int64 :=
  mkOfRoundtrip (fun x => .i64 x.toBitVec)
    (fun
      | .i64 bits => .ok (Int64.ofBitVec bits)
      | _ => .error .unexpectedType)
    (fun _ => rfl)

/-- I256 and U256 are different SDK types even for identical payloads. -/
def int256Bits (sign : IntSign) : ValCodec (BitVec 256) :=
  mkOfRoundtrip (.int256 sign)
    (fun
      | .int256 s bits => if s = sign then .ok bits else .error .unexpectedType
      | _ => .error .unexpectedType)
    (fun _ => by simp)

abbrev i256Bits := int256Bits .signed
abbrev u256Bits := int256Bits .unsigned

/-- The SDK validates the const generic length against a u32 host length.
The result keeps the host size bound in the BytesN type. -/
def bytesN (n : Nat) : ValCodec (BytesN n) :=
  mkOfRoundtrip (fun x => .bytes x.bytes)
    (fun
      | .bytes b =>
        if h : b.size = n ∧ n < 2^32 then .ok ⟨b, h.1, h.2⟩
        else .error .unexpectedType
      | _ => .error .unexpectedType)
    (fun x => by simp [x.size_eq, x.size_fits])

/-- Exact decoding also excludes inputs carrying any other scalar tag. -/
def Exact (c : ValCodec α) : Prop :=
  ∀ raw x, c.decode raw = .ok x ↔ raw = c.encode x

private theorem exact_of_reencode (c : ValCodec α)
    (h : ∀ raw x, c.decode raw = .ok x → raw = c.encode x) : Exact c :=
  fun raw x => ⟨h raw x, fun e => e.symm ▸ c.roundtrip x⟩

theorem i32_exact : i32.Exact := by
  apply exact_of_reencode
  intro raw x ok
  cases raw <;> cases ok
  rfl

theorem i64_exact : i64.Exact := by
  apply exact_of_reencode
  intro raw x ok
  cases raw <;> cases ok
  rfl

theorem int256Bits_exact (s : IntSign) : (int256Bits s).Exact := by
  apply exact_of_reencode
  intro raw x ok
  cases raw <;> simp [int256Bits, mkOfRoundtrip] at ok
  split at ok
  · cases ok; subst_vars; rfl
  · contradiction

theorem bytesN_exact (n : Nat) : (bytesN n).Exact := by
  apply exact_of_reencode
  intro raw x ok
  cases raw <;> simp [bytesN, mkOfRoundtrip] at ok
  split at ok
  · cases ok; rfl
  · contradiction

theorem bytesN_reject_iff (n : Nat) (b : ByteArray) :
    (bytesN n).decode (.bytes b) = .error .unexpectedType ↔
      b.size ≠ n ∨ 2^32 ≤ n := by
  unfold bytesN mkOfRoundtrip
  simp only
  split <;> simp <;> omega

/-- Relate the decoded storage adapter to the SDK's nested conversion result
for every admitted byte object, including length mismatches. -/
theorem bytesN_sdk (n : Nat) (b : ByteArray) (bound : b.size < 2^32) :
    BytesN.try_from_bytes n b =
      .ok (((bytesN n).decode (.bytes b)).mapError (fun _ => .lengthMismatch)) := by
  by_cases eq : b.size = n
  · let x : BytesN n := ⟨b, eq, eq ▸ bound⟩
    rw [show (bytesN n).decode (.bytes b) = .ok x from (bytesN n).roundtrip x]
    exact BytesN.try_from_bytes_roundtrip x
  · rw [BytesN.try_from_bytes_mismatch b n bound eq, (bytesN_reject_iff n b).mpr (.inl eq)]
    rfl

/-- The 32-byte SDK conversion is total and agrees with big-endian word decoding. -/
def fixed256 (word : BitVec 256) : BytesN 32 :=
  ⟨Int256.U256.to_be_bytes word, Int256.U256.to_be_bytes_size word, by decide⟩

theorem fixed256_roundtrip (word : BitVec 256) :
    (bytesN 32).decode (.bytes (Int256.I256.to_be_bytes word)) = .ok (fixed256 word) ∧
    Int256.I256.from_be_bytes (fixed256 word).bytes = .ok word ∧
    Int256.U256.from_be_bytes (fixed256 word).bytes = .ok word :=
  ⟨(bytesN 32).roundtrip (fixed256 word), Int256Codec.i256_be_bytes_roundtrip word,
    Int256Codec.u256_be_bytes_roundtrip word⟩

def fromGuest (c : ValCodec α) (frame : GuestAbi.Frame) (word : Value.Word) :
    Except HostError α := GuestAbi.admit frame word >>= c.decode

theorem fromGuest_exact (c : ValCodec α) (exactCodec : c.Exact)
    (frame : GuestAbi.Frame) (word : Value.Word) (x : α) :
    c.fromGuest frame word = .ok x ↔ GuestAbi.admit frame word = .ok (c.encode x) := by
  unfold fromGuest
  cases GuestAbi.admit frame word <;> simp [Bind.bind, Except.bind, exactCodec _ x]

theorem guest_roundtrip (c : ValCodec α) (x : α) {f g : GuestAbi.Frame} {word : Value.Word}
    (h : GuestAbi.encode f (c.encode x) = .ok (word, g)) :
    c.fromGuest g word = .ok x ∧ GuestAbi.Extends f g := by
  refine ⟨?_, GuestAbi.encode_extends h⟩
  simp [fromGuest, GuestAbi.encode_admit h, Bind.bind, Except.bind, c.roundtrip]

open GuestAbi Value

/-- All 56-bit payloads, including negative small signed values. -/
theorem i64_small (f : Frame) (b : Body) :
    i64.fromGuest f (pack b 7) = .ok (Int64.ofBitVec (b.signExtend 64)) := by
  rw [fromGuest_exact _ i64_exact]
  simp [admit, translate, check, immediate, Tag.isObject,
    Bind.bind, Except.bind, i64, mkOfRoundtrip]

theorem i256_small (f : Frame) (b : Body) :
    i256Bits.fromGuest f (pack b 13) = .ok (b.signExtend 256) := by
  rw [fromGuest_exact _ (int256Bits_exact .signed)]
  simp [admit, translate, check, immediate, Tag.isObject,
    Bind.bind, Except.bind, int256Bits, mkOfRoundtrip]

theorem u256_small (f : Frame) (b : Body) :
    u256Bits.fromGuest f (pack b 12) = .ok (b.setWidth 256) := by
  rw [fromGuest_exact _ (int256Bits_exact .unsigned)]
  simp [admit, translate, check, immediate, Tag.isObject,
    Bind.bind, Except.bind, int256Bits, mkOfRoundtrip]

/-- Every boxed representation can be exported and converted back in the
modeled frame when the two index tables have room. -/
theorem boxed_exists (c : ValCodec α) (x : α) (f : Frame)
    (tag : (objectTag (c.encode x)).isObject = true)
    (objects : f.objects.length < 2^31) (relative : f.relative.length < 2^31) :
    ∃ w g, box f (c.encode x) = .ok (w, g) ∧ c.fromGuest g w = .ok x ∧ Extends f g := by
  have n : (BitVec.ofNat 32 (f.objects.length * 2 + 1)).toNat = f.objects.length * 2 + 1 :=
    Nat.mod_eq_of_lt (by omega)
  have alloc : ∃ w g, box f (c.encode x) = .ok (w, g) := by
    simp [box, exportVal, tag, objects, relative, n]
  obtain ⟨w, g, h⟩ := alloc
  refine ⟨w, g, h, ?_, box_extends h⟩
  simp [fromGuest, box_admit h, Bind.bind, Except.bind, c.roundtrip]

end ValCodec

namespace KeyCodec
def i32 := ValCodec.i32.toKeyCodec
def i64 := ValCodec.i64.toKeyCodec
def i256Bits := ValCodec.i256Bits.toKeyCodec
def u256Bits := ValCodec.u256Bits.toKeyCodec
def bytesN (n : Nat) := (ValCodec.bytesN n).toKeyCodec
end KeyCodec

end SorobanLean.SDK.StorageCodecs
#assert_module_standard_axioms
