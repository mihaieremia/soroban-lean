import SorobanLean.Host.PointCodec
import SorobanLean.Host.Pairing
import SorobanLean.Host.HashToCurve

/-!
Protocol 30 point operations over the contents of host objects. Points and field
elements cross this boundary as uncompressed big-endian bytes. Vector elements
are already typed and scalars are the contents of U256 values. Host object
visitation, guest handles, allocation and budget are outside this model.
Pairing retains the Tate versus optimized Ate correspondence obligation.
-/
namespace SorobanLean.Host.PointAbi
open CurveGroup (Group Point Result)
open PointCodec (encode decode)

private def invalid : HostError := .hostError 5 2

/-- A malformed encoding raises an error. A canonical off-curve pair returns false. -/
def isOnCurve (g : Group) (raw : ByteArray) : Result Bool :=
  (decode g raw).map (CurveGroup.onCurve g)

/-- A subgroup query first requires a point on the curve. -/
def subgroup (g : Group) (raw : ByteArray) : Result Bool :=
  decode g raw >>= CurveGroup.check g

/-- Addition only needs curve membership, even for BLS12-381. -/
def add (g : Group) (a b : ByteArray) : Result ByteArray := do
  let p ← decode g a
  let q ← decode g b
  encode g (← CurveGroup.checkedAdd g p q)

def mul (g : Group) (a : ByteArray) (k : BitVec 256) : Result ByteArray := do
  let p ← decode g a
  encode g (← CurveGroup.checkedMul g p k)

def msm (g : Group) (as : List ByteArray) (ks : List (BitVec 256)) : Result ByteArray := do
  let ps ← as.mapM (decode g)
  encode g (← CurveGroup.msm g ps ks)

abbrev blsG1Add := add .blsG1
abbrev blsG2Add := add .blsG2
abbrev bnG1Add := add .bnG1
abbrev blsG1Mul := mul .blsG1
abbrev blsG2Mul := mul .blsG2
abbrev bnG1Mul := mul .bnG1
abbrev blsG1Msm := msm .blsG1
abbrev blsG2Msm := msm .blsG2
abbrev bnG1Msm := msm .bnG1
abbrev blsG1Check := subgroup .blsG1
abbrev blsG2Check := subgroup .blsG2
abbrev blsG1OnCurve := isOnCurve .blsG1
abbrev blsG2OnCurve := isOnCurve .blsG2
abbrev bnG1OnCurve := isOnCurve .bnG1

def mapFpToG1 (fp : ByteArray) : Result ByteArray :=
  if fp.size ≠ 48 then .error invalid else
    HashToCurve.mapFpToG1 (Endian.readBE fp) >>= encode .blsG1

/-- The extension field element travels in c1, c0 order. -/
def mapFp2ToG2 (fp2 : ByteArray) : Result ByteArray :=
  if fp2.size ≠ 96 then .error invalid else
    let x := (Endian.readBE (fp2.extract 48 96), Endian.readBE (fp2.extract 0 48))
    HashToCurve.mapFp2ToG2 x >>= encode .blsG2

def hashToG1 (message domain : ByteArray) : Result ByteArray :=
  HashToCurve.hashToG1 message domain >>= encode .blsG1

def hashToG2 (message domain : ByteArray) : Result ByteArray :=
  HashToCurve.hashToG2 message domain >>= encode .blsG2

private def pairing (g : Group) (decode2 : ByteArray → Result Point)
    (test : List Point → List Point → Result Bool)
    (as bs : List ByteArray) : Result Bool := do
  if as.isEmpty || as.length != bs.length then throw invalid
  let ps ← as.mapM (decode g)
  let qs ← bs.mapM decode2
  test ps qs

def bls := pairing .blsG1 (decode .blsG2) Pairing.bls
def bn := pairing .bnG1 PointCodec.decodeBnG2 Pairing.bn

private theorem bind_ok {α β : Type} {x : Result α} {f : α → Result β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [Bind.bind, Except.bind]

private theorem encode_ok {g : Group} {p : Point} {b : ByteArray} :
    encode g p = .ok b ↔ decode g b = .ok p :=
  ⟨PointCodec.decode_encode g, PointCodec.encode_decode g⟩

/-- An exact criterion on input and output bytes. The backwards direction
uses the uniqueness of the canonical encoding, including infinity. -/
theorem add_spec (g : Group) (a b out : ByteArray) :
    add g a b = .ok out ↔ ∃ p q r,
      decode g a = .ok p ∧ decode g b = .ok q ∧
      CurveGroup.checkedAdd g p q = .ok r ∧ decode g out = .ok r := by
  simp only [add, bind_ok, encode_ok, exists_and_left]

theorem mul_spec (g : Group) (a out : ByteArray) (k : BitVec 256) :
    mul g a k = .ok out ↔ ∃ p r,
      decode g a = .ok p ∧ CurveGroup.checkedMul g p k = .ok r ∧
      decode g out = .ok r := by
  simp only [mul, bind_ok, encode_ok, exists_and_left]

theorem msm_spec (g : Group) (as : List ByteArray) (ks : List (BitVec 256)) (out : ByteArray) :
    msm g as ks = .ok out ↔ ∃ ps r,
      as.mapM (decode g) = .ok ps ∧ CurveGroup.msm g ps ks = .ok r ∧
      decode g out = .ok r := by
  simp only [msm, bind_ok, encode_ok, exists_and_left]

theorem add_infinity {g : Group} {a inf : ByteArray} {p : Point}
    (da : decode g a = .ok p) (di : decode g inf = .ok none)
    (curve : CurveGroup.onCurve g p = true) : add g a inf = .ok a :=
  (add_spec ..).mpr ⟨p, none, p, da, di, CurveGroup.identity g p curve, da⟩

theorem mul_zero {g : Group} {a inf : ByteArray} {p : Point}
    (da : decode g a = .ok p) (di : decode g inf = .ok none)
    (member : CurveGroup.inSubgroup g p = true) : mul g a 0 = .ok inf :=
  (mul_spec ..).mpr ⟨p, none, da, CurveGroup.zero g p member, di⟩

private theorem decode_single (f : ByteArray → Result Point) (a : ByteArray) :
    [a].mapM f = (f a).map (fun p => [p]) := by
  simp only [List.mapM_cons, List.mapM_nil]
  cases f a <;> rfl

/-- Single-term MSM and multiplication agree even on invalid encodings. -/
theorem msm_single (g : Group) (a : ByteArray) (k : BitVec 256) :
    msm g [a] [k] = mul g a k := by
  unfold msm mul
  rw [decode_single]
  cases decode g a with
  | error e => rfl
  | ok p =>
    have eq : CurveGroup.msm g [p] [k] = CurveGroup.checkedMul g p k := by
      cases h : CurveGroup.inSubgroup g p <;>
        simp [CurveGroup.msm, CurveGroup.checkedMul, h, CurveGroup.add]
    simp only [Except.map, Bind.bind, Except.bind, eq]

theorem bn_neutral {a inf : ByteArray} {p : Point}
    (da : decode .bnG1 a = .ok p) (di : PointCodec.decodeBnG2 inf = .ok none)
    (member : CurveGroup.inSubgroup .bnG1 p = true) : bn [a] [inf] = .ok true := by
  simp [bn, pairing, da, di, Bind.bind, Except.bind, Pure.pure, Except.pure,
    Pairing.bn_neutral p member]

theorem bls_neutral {a inf : ByteArray} {p : Point}
    (da : decode .blsG1 a = .ok p) (di : decode .blsG2 inf = .ok none)
    (member : CurveGroup.inSubgroup .blsG1 p = true) : bls [a] [inf] = .ok true := by
  simp [bls, pairing, da, di, Bind.bind, Except.bind, Pure.pure, Except.pure,
    Pairing.bls_neutral p member]

theorem mapFpToG1_on_curve {fp out : ByteArray} (ok : mapFpToG1 fp = .ok out) :
    blsG1OnCurve out = .ok true := by
  unfold mapFpToG1 at ok
  split at ok
  · contradiction
  obtain ⟨p, h, encoded⟩ := bind_ok.mp ok
  simp only [blsG1OnCurve, isOnCurve, encode_ok.mp encoded, Except.map,
    HashToCurve.mapFpToG1_on_curve _ _ h]

theorem mapFp2ToG2_on_curve {fp out : ByteArray} (ok : mapFp2ToG2 fp = .ok out) :
    blsG2OnCurve out = .ok true := by
  unfold mapFp2ToG2 at ok
  split at ok
  · contradiction
  obtain ⟨p, h, encoded⟩ := bind_ok.mp ok
  simp only [blsG2OnCurve, isOnCurve, encode_ok.mp encoded, Except.map,
    HashToCurve.mapFp2ToG2_on_curve _ _ h]

end SorobanLean.Host.PointAbi
#assert_module_standard_axioms
