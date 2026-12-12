import SorobanLean.SDK.Crypto
import SorobanLean.Host.HashToCurve
import SorobanLean.Host.PointCodec
import SorobanLean.Host.Pairing
import SorobanLean.Host.MlDsa
import SorobanLean.Host.Poseidon

/-!
Decoded SDK 30.0.0 crypto calls. Affine values carry a group tag, not a proof of
membership. The host checks membership at the operation that requires it.
An outer host error represents a trap. An ordinary optional point is the SDK's
checked-add return. Pairing inherits the Tate identity model and its assumptions.
The models omit handle allocation, charging and guest dispatch.
-/
namespace SorobanLean.SDK.Crypto
open SorobanLean.Host
open CurveGroup (Group Point)

structure Affine (g : Group) where
  point : Point
  deriving DecidableEq

abbrev Bls12381G1Affine := Affine .blsG1
abbrev Bls12381G2Affine := Affine .blsG2
abbrev Bn254G1Affine := Affine .bnG1

/-- BN254 G2 participates only in pairing. -/
structure Bn254G2Affine where
  point : Point

structure Fr (field : ScalarField.Field) where
  value : Host.Math.Word

abbrev Bls12381Fr := Fr .bls12_381
abbrev Bn254Fr := Fr .bn254

namespace Fr

variable {f : ScalarField.Field}

def add (x y : Fr f) : Fr f := ⟨ScalarField.add f x.value y.value⟩
def sub (x y : Fr f) : Fr f := ⟨ScalarField.sub f x.value y.value⟩
def mul (x y : Fr f) : Fr f := ⟨ScalarField.mul f x.value y.value⟩
def pow (x : Fr f) (n : UInt64) : Fr f := ⟨ScalarField.pow f x.value n.toBitVec⟩
def inv (x : Fr f) : Except HostError (Fr f) :=
  ((ScalarField.inv f x.value).mapError ofScalarInversionError).map Fr.mk

theorem mul_inv {x y : Fr f} (ok : x.inv = .ok y) : (x.mul y).value.toNat = 1 := by
  unfold inv at ok
  cases h : ScalarField.inv f x.value <;> rw [h] at ok <;> cases ok
  obtain ⟨one, small⟩ := ScalarField.inv_spec _ _ _ h
  rw [mul, ScalarField.mul_spec]
  simpa only [ScalarField.residue, Nat.mod_eq_of_lt small] using one

end Fr

def scalarField : Group → ScalarField.Field
  | .bnG1 => .bn254
  | _ => .bls12_381

namespace Affine

/-- Decode at host use. The Rust SDK's byte wrapper constructor itself is unchecked. -/
def decode (g : Group) (raw : BytesN (PointCodec.width g)) : Except HostError (Affine g) :=
  (PointCodec.decode g raw.bytes).map Affine.mk

def encode {g : Group} (p : Affine g) : Except HostError (BytesN (PointCodec.width g)) :=
  match h : PointCodec.encode g p.point with
  | .error e => .error e
  | .ok b => .ok ⟨b, PointCodec.encode_size g h, by cases g <;> decide⟩

theorem encode_decode {g : Group} {b : BytesN (PointCodec.width g)} {p : Affine g}
    (ok : decode g b = .ok p) : p.encode = .ok b := by
  unfold decode at ok
  cases h : PointCodec.decode g b.bytes <;> rw [h] at ok <;> cases ok
  simp only [encode]
  split <;> rename_i eq <;> rw [PointCodec.encode_decode g h] at eq <;> cases eq
  rfl

theorem decode_encode {g : Group} {p : Affine g} {b : BytesN (PointCodec.width g)}
    (ok : p.encode = .ok b) : decode g b = .ok p := by
  unfold encode at ok
  split at ok
  · contradiction
  · rename_i h
    cases ok
    simp [decode, PointCodec.decode_encode g h, Except.map]

def is_on_curve {g : Group} (p : Affine g) := CurveGroup.onCurve g p.point
def is_in_subgroup {g : Group} (p : Affine g) := CurveGroup.check g p.point

def add {g : Group} (p q : Affine g) : Except HostError (Affine g) :=
  (CurveGroup.checkedAdd g p.point q.point).map Affine.mk

/-- Check the subgroup of the sum, even when neither summand was checked. -/
def checked_add {g : Group} (p q : Affine g) : Except HostError (Option (Affine g)) := do
  let sum ← p.add q
  if ← sum.is_in_subgroup then return some sum else return none

def mul {g : Group} (p : Affine g) (k : Fr (scalarField g)) : Except HostError (Affine g) :=
  (CurveGroup.checkedMul g p.point k.value).map Affine.mk

def msm {g : Group} (ps : List (Affine g)) (ks : List (Fr (scalarField g))) :
    Except HostError (Affine g) :=
  (CurveGroup.msm g (ps.map Affine.point) (ks.map Fr.value)).map Affine.mk

theorem checked_add_spec {g : Group} (p q r : Affine g) :
    p.checked_add q = .ok (some r) ↔ p.add q = .ok r ∧ r.is_in_subgroup = .ok true := by
  unfold checked_add
  cases h : p.add q with
  | error e => simp [Bind.bind, Except.bind]
  | ok sum =>
    cases h' : sum.is_in_subgroup with
    | error e => simp [Bind.bind, Except.bind, h']; rintro rfl; simp [h']
    | ok b =>
      cases b
      · simp [Bind.bind, Except.bind, h', Pure.pure, Except.pure]; rintro rfl; simp [h']
      · simp [Bind.bind, Except.bind, h', Pure.pure, Except.pure]
        rintro rfl
        exact h'

theorem add_identity {g : Group} (p : Affine g) (h : p.is_on_curve = true) :
    p.add ⟨none⟩ = .ok p := by
  unfold add
  rw [CurveGroup.identity g p.point h]
  rfl

theorem mul_zero {g : Group} (p : Affine g) (h : CurveGroup.inSubgroup g p.point = true) :
    p.mul ⟨0⟩ = .ok ⟨none⟩ := by
  unfold mul
  rw [CurveGroup.zero g p.point h]
  rfl

theorem msm_single {g : Group} (p : Affine g) (k : Fr (scalarField g)) :
    msm [p] [k] = p.mul k := by
  cases h : CurveGroup.inSubgroup g p.point <;>
    simp [msm, mul, CurveGroup.msm, CurveGroup.checkedMul, h, CurveGroup.add]

end Affine

namespace Bls12_381
abbrev fr_add := @Fr.add .bls12_381
abbrev fr_sub := @Fr.sub .bls12_381
abbrev fr_mul := @Fr.mul .bls12_381
abbrev fr_pow := @Fr.pow .bls12_381
abbrev fr_inv := @Fr.inv .bls12_381
abbrev g1_is_on_curve := @Affine.is_on_curve .blsG1
abbrev g2_is_on_curve := @Affine.is_on_curve .blsG2
abbrev g1_is_in_subgroup := @Affine.is_in_subgroup .blsG1
abbrev g2_is_in_subgroup := @Affine.is_in_subgroup .blsG2
abbrev g1_add := @Affine.add .blsG1
abbrev g2_add := @Affine.add .blsG2
abbrev g1_checked_add := @Affine.checked_add .blsG1
abbrev g2_checked_add := @Affine.checked_add .blsG2
abbrev g1_mul := @Affine.mul .blsG1
abbrev g2_mul := @Affine.mul .blsG2
abbrev g1_msm := @Affine.msm .blsG1
abbrev g2_msm := @Affine.msm .blsG2

def map_fp_to_g1 (fp : BytesN 48) : Except HostError Bls12381G1Affine :=
  (HashToCurve.mapFpToG1 (Endian.readBE fp.bytes)).map Affine.mk

/-- Wire order is c1 then c0, while the host model takes (c0, c1). -/
def map_fp2_to_g2 (fp : BytesN 96) : Except HostError Bls12381G2Affine :=
  (HashToCurve.mapFp2ToG2 (Endian.readBE (fp.bytes.extract 48 96),
    Endian.readBE (fp.bytes.extract 0 48))).map Affine.mk

def hash_to_g1 (msg dst : ByteArray) : Except HostError Bls12381G1Affine :=
  (HashToCurve.hashToG1 msg dst).map Affine.mk

def hash_to_g2 (msg dst : ByteArray) : Except HostError Bls12381G2Affine :=
  (HashToCurve.hashToG2 msg dst).map Affine.mk

def pairing_check (ps : List Bls12381G1Affine) (qs : List Bls12381G2Affine) :=
  Pairing.bls (ps.map Affine.point) (qs.map Affine.point)

theorem pairing_neutral (p : Bls12381G1Affine) (h : CurveGroup.inSubgroup .blsG1 p.point = true) :
    pairing_check [p] [⟨none⟩] = .ok true := Pairing.bls_neutral p.point h

theorem map_fp_on_curve {fp : BytesN 48} {p : Bls12381G1Affine}
    (ok : map_fp_to_g1 fp = .ok p) : g1_is_on_curve p = true := by
  unfold map_fp_to_g1 at ok
  cases h : HashToCurve.mapFpToG1 (Endian.readBE fp.bytes) <;> rw [h] at ok <;> cases ok
  exact HashToCurve.mapFpToG1_on_curve _ _ h

theorem map_fp2_on_curve {fp : BytesN 96} {p : Bls12381G2Affine}
    (ok : map_fp2_to_g2 fp = .ok p) : g2_is_on_curve p = true := by
  unfold map_fp2_to_g2 at ok
  cases h : HashToCurve.mapFp2ToG2 (Endian.readBE (fp.bytes.extract 48 96),
    Endian.readBE (fp.bytes.extract 0 48)) <;> rw [h] at ok <;> cases ok
  exact HashToCurve.mapFp2ToG2_on_curve _ _ h

end Bls12_381

namespace Bn254G2Affine

def decode (b : BytesN 128) : Except HostError Bn254G2Affine :=
  (PointCodec.decodeBnG2 b.bytes).map Bn254G2Affine.mk

def encode (p : Bn254G2Affine) : Except HostError (BytesN 128) :=
  match h : PointCodec.encodeBnG2 p.point with
  | .error e => .error e
  | .ok b => .ok ⟨b, PointCodec.encode_bn_g2_size h, by decide⟩

theorem encode_decode {b : BytesN 128} {p : Bn254G2Affine}
    (ok : decode b = .ok p) : p.encode = .ok b := by
  unfold decode at ok
  cases h : PointCodec.decodeBnG2 b.bytes <;> rw [h] at ok <;> cases ok
  simp only [encode]
  split <;> rename_i eq <;> rw [PointCodec.encode_decode_bn_g2 h] at eq <;> cases eq
  rfl

theorem decode_encode {p : Bn254G2Affine} {b : BytesN 128}
    (ok : p.encode = .ok b) : decode b = .ok p := by
  unfold encode at ok
  split at ok
  · contradiction
  · rename_i h
    cases ok
    simp [decode, PointCodec.decode_encode_bn_g2 h, Except.map]

end Bn254G2Affine

namespace Bn254
abbrev fr_add := @Fr.add .bn254
abbrev fr_sub := @Fr.sub .bn254
abbrev fr_mul := @Fr.mul .bn254
abbrev fr_pow := @Fr.pow .bn254
abbrev fr_inv := @Fr.inv .bn254
abbrev g1_is_on_curve := @Affine.is_on_curve .bnG1
abbrev g1_add := @Affine.add .bnG1
abbrev g1_mul := @Affine.mul .bnG1
abbrev g1_msm := @Affine.msm .bnG1

def pairing_check (ps : List Bn254G1Affine) (qs : List Bn254G2Affine) :=
  Pairing.bn (ps.map Affine.point) (qs.map Bn254G2Affine.point)

theorem pairing_neutral (p : Bn254G1Affine) (h : CurveGroup.inSubgroup .bnG1 p.point = true) :
    pairing_check [p] [⟨none⟩] = .ok true := Pairing.bn_neutral p.point h
end Bn254

/-- The outer option preserves inconclusive rejection sampling. -/
def ml_dsa_verify (v : MlDsa.Variant) (pk : BytesN (MlDsa.keySize v)) (msg : ByteArray)
    (sig : BytesN (MlDsa.sigSize v)) (context : ByteArray) (fuel : Nat := 4096) :=
  MlDsa.verify v pk.bytes msg sig.bytes context fuel

def ml_dsa_44_verify (pk : BytesN 1312) (msg : ByteArray) (sig : BytesN 2420) (ctx : ByteArray) :=
  ml_dsa_verify .dsa44 pk msg sig ctx

def ml_dsa_65_verify (pk : BytesN 1952) (msg : ByteArray) (sig : BytesN 3309) (ctx : ByteArray) :=
  ml_dsa_verify .dsa65 pk msg sig ctx

def ml_dsa_87_verify (pk : BytesN 2592) (msg : ByteArray) (sig : BytesN 4627) (ctx : ByteArray) :=
  ml_dsa_verify .dsa87 pk msg sig ctx

theorem ml_dsa_context_limit (v : MlDsa.Variant) (pk : BytesN (MlDsa.keySize v)) (msg : ByteArray)
    (sig : BytesN (MlDsa.sigSize v)) (ctx : ByteArray) (fuel : Nat) (long : ctx.size > 255) :
    ml_dsa_verify v pk msg sig ctx fuel = some (.error (.hostError 5 2)) := by
  simp [ml_dsa_verify, MlDsa.verify, long]

namespace Hazmat

abbrev Words := Array Host.Math.Word

def decodeField : String → Option ScalarField.Field
  | "BLS12_381" => some .bls12_381
  | "BN254" => some .bn254
  | _ => none

/-- Conversion at the modeled SDK boundary. Unsupported field symbols and
out-of-model permutation shapes yield no result. -/
def poseidon_permutation (input : Words) (symbol : String) (t d full part : UInt32)
    (mds constants : Array Words) : Option Words := do
  let field ← decodeField symbol
  let row := fun (xs : Words) => xs.map (ScalarField.residue field)
  let result ← Poseidon.permutation field (row input) t.toNat d.toNat full.toNat part.toNat
    (mds.map row) (constants.map row)
  return result.map (ScalarField.encodeResidue field)

def poseidon2_permutation (input : Words) (symbol : String) (t d full part : UInt32)
    (diag : Words) (constants : Array Words) : Option Words := do
  let field ← decodeField symbol
  let row := fun (xs : Words) => xs.map (ScalarField.residue field)
  let result ← Poseidon.permutation2 field (row input) t.toNat d.toNat full.toNat part.toNat
    (row diag) (constants.map row)
  return result.map (ScalarField.encodeResidue field)

theorem poseidon_congr {a b : Words} {symbol : String} {field : ScalarField.Field}
    (known : decodeField symbol = some field)
    (equal : a.map (ScalarField.residue field) = b.map (ScalarField.residue field))
    (t d full part : UInt32) (mds constants : Array Words) :
    poseidon_permutation a symbol t d full part mds constants =
      poseidon_permutation b symbol t d full part mds constants := by
  simp only [poseidon_permutation, known, Option.bind_eq_bind, Option.bind_some, equal]

end Hazmat
end SorobanLean.SDK.Crypto
#assert_module_standard_axioms
