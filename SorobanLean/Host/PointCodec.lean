import SorobanLean.Host.CurveGroup
import SorobanLean.Host.Endian

/-! Protocol 30 uncompressed affine points. Each coordinate uses big-endian
field elements in wire order c1, c0 for quadratic extensions. Infinity is
the all-zero string on BN254 and the isolated second high bit on BLS12-381.
Canonical residues exclude every other flag encoding. Curve membership,
subgroup checks and charging are separate operations. -/
namespace SorobanLean.Host.PointCodec
open CurveGroup Endian

private structure Format where
  group : Group
  quadratic : Bool

private def format (g : Group) : Format := ⟨g, g == .blsG2⟩
private def bnG2 : Format := ⟨.bnG1, true⟩
private def Format.width (f : Format) := if f.group == .bnG1 then 32 else 48
private def Format.len (f : Format) :=
  if f.quadratic then f.width + f.width else f.width

private def infinity (f : Format) : ByteArray :=
  let n := f.len + f.len
  writeBE n (if f.group == .bnG1 then 0 else 64 * 256 ^ (n - 1))

private def valid (f : Format) (c : Coord) : Prop :=
  c.1 < f.group.prime ∧ (if f.quadratic then c.2 < f.group.prime else c.2 = 0)

private instance (f : Format) (c : Coord) : Decidable (valid f c) := by
  unfold valid
  split <;> infer_instance

private def put (f : Format) (c : Coord) : ByteArray :=
  let real := writeBE f.width c.1
  if f.quadratic then writeBE f.width c.2 ++ real else real

private def get (f : Format) (b : ByteArray) : Coord :=
  if f.quadratic then
    (readBE (b.extract f.width b.size), readBE (b.extract 0 f.width))
  else (readBE b, 0)

private def invalid : HostError := .hostError 5 2

private def pack (f : Format) : Point → Result ByteArray
  | none => .ok (infinity f)
  | some (x, y) =>
    let bytes := put f x ++ put f y
    if valid f x ∧ valid f y ∧ bytes ≠ infinity f then .ok bytes else .error invalid

private def unpack (f : Format) (b : ByteArray) : Result Point :=
  if b.size ≠ f.len + f.len then .error invalid else
  if b = infinity f then .ok none else
    let x := get f (b.extract 0 f.len)
    let y := get f (b.extract f.len b.size)
    if valid f x ∧ valid f y then .ok (some (x, y)) else .error invalid

def encode (g : Group) (point : Point) : Result ByteArray := pack (format g) point
def decode (g : Group) (raw : ByteArray) : Result Point := unpack (format g) raw

/-- BN254 G2 is used only as the second pairing argument. -/
def encodeBnG2 (point : Point) : Result ByteArray := pack bnG2 point
def decodeBnG2 (raw : ByteArray) : Result Point := unpack bnG2 raw

private theorem put_size (f : Format) (c : Coord) : (put f c).size = f.len := by
  simp [put, Format.len, apply_ite ByteArray.size]

private theorem get_put (f : Format) (c : Coord) (ok : valid f c) : get f (put f c) = c := by
  have bound : f.group.prime ≤ 256 ^ f.width := by
    rcases f with ⟨g,q⟩
    cases g <;> cases q <;> decide
  have lo := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le ok.1 bound)
  have hi := ok.2
  by_cases q : f.quadratic = true
  · rw [ite_eq_left q] at hi
    simp only [get, put, ite_eq_left q]
    rw [ByteArray.extract_append_eq_left (by simp),
        ByteArray.extract_append_eq_right (by simp) ByteArray.size_append,
        readBE_writeBE, readBE_writeBE, lo, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi bound)]
  · rw [ite_eq_right q] at hi
    simp [get, put, q, readBE_writeBE, lo, ← hi]

private theorem unpack_pack (f : Format) {p : Point} {b : ByteArray} (ok : pack f p = .ok b) :
    unpack f b = .ok p := by
  rcases p with _ | ⟨x, y⟩
  · simp [pack] at ok
    subst b
    simp [unpack, infinity]
  · simp only [pack] at ok
    split at ok
    · rename_i h
      cases ok
      simp only [unpack, ByteArray.size_append, put_size, ne_eq, not_true_eq_false, ite_false,
        ite_eq_right h.2.2]
      rw [ByteArray.extract_append_eq_left (put_size f x).symm,
          ByteArray.extract_append_eq_right (put_size f x).symm (by rw [put_size, put_size]),
          get_put f x h.1, get_put f y h.2.1, ite_eq_left ⟨h.1, h.2.1⟩]
    · contradiction

theorem decode_encode (g : Group) {p : Point} {b : ByteArray} (ok : encode g p = .ok b) :
    decode g b = .ok p := unpack_pack (format g) ok

theorem decode_encode_bn_g2 {p : Point} {b : ByteArray} (ok : encodeBnG2 p = .ok b) :
    decodeBnG2 b = .ok p := unpack_pack bnG2 ok

private theorem split_bytes {b : ByteArray} {n : Nat} (h : b.size = n+n) :
    (b.extract 0 n).size = n ∧ (b.extract n b.size).size = n ∧
    b.extract 0 n ++ b.extract n b.size = b := by
  refine ⟨by simp [ByteArray.size_extract, h], by simp [ByteArray.size_extract, h], ?_⟩
  rw [ByteArray.extract_append_extract, Nat.zero_min, Nat.max_eq_right (by omega),
    ByteArray.extract_zero_size]

private theorem put_get (f : Format) {b : ByteArray} (size : b.size = f.len) :
    put f (get f b) = b := by
  unfold Format.len at size
  split at size
  · rename_i h
    obtain ⟨l,r,join⟩ := split_bytes size
    simp only [get, put, ite_eq_left h]
    have exact_width (a : ByteArray) (ha : a.size = f.width) : writeBE f.width (readBE a) = a := by
      rw [← ha, writeBE_readBE]
    rw [exact_width _ l, exact_width _ r, join]
  · rename_i h
    simp only [get, put, ite_eq_right h]
    rw [← size, writeBE_readBE]

private theorem pack_unpack (f : Format) {p : Point} {b : ByteArray} (ok : unpack f b = .ok p) :
    pack f p = .ok b := by
  unfold unpack at ok
  split at ok
  · contradiction
  · rename_i n
    obtain ⟨l,r,join⟩ := split_bytes (Decidable.byContradiction n)
    split at ok
    · rename_i inf
      cases ok
      rw [inf, pack]
    · rename_i finite
      simp only at ok
      split at ok
      · rename_i valid
        cases ok
        simp only [pack]
        simp only [put_get f l, put_get f r, join]
        exact ite_eq_left ⟨valid.1,valid.2,finite⟩
      · contradiction

theorem encode_decode (g : Group) {p : Point} {b : ByteArray} (ok : decode g b = .ok p) :
    encode g p = .ok b := pack_unpack (format g) ok

theorem encode_decode_bn_g2 {p : Point} {b : ByteArray} (ok : decodeBnG2 b = .ok p) :
    encodeBnG2 p = .ok b := pack_unpack bnG2 ok

def width (g : Group) : Nat := (format g).len + (format g).len

private theorem pack_size (f : Format) {p : Point} {b : ByteArray} (ok : pack f p = .ok b) :
    b.size = f.len + f.len := by
  rcases p with _ | ⟨x, y⟩
  · simp [pack] at ok
    subst b
    simp [infinity]
  · simp only [pack] at ok
    split at ok
    · cases ok
      rw [ByteArray.size_append, put_size, put_size]
    · contradiction

theorem encode_size (g : Group) {p : Point} {b : ByteArray} (ok : encode g p = .ok b) :
    b.size = width g := pack_size (format g) ok

theorem encode_bn_g2_size {p : Point} {b : ByteArray} (ok : encodeBnG2 p = .ok b) :
    b.size = 128 := pack_size bnG2 ok

end SorobanLean.Host.PointCodec
#assert_module_standard_axioms
