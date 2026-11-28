import SorobanLean.Host.Shake

namespace SorobanLean.Host.MlDsa

inductive Variant where
  | mlDsa44 | mlDsa65 | mlDsa87
  deriving DecidableEq, Repr

structure Parameters where
  k : Nat
  l : Nat
  tau : Nat
  beta : Nat
  gamma1 : Nat
  gamma2 : Nat
  omega : Nat
  challengeBytes : Nat
  zBits : Nat
  w1Bits : Nat

def Variant.parameters : Variant → Parameters
  | .mlDsa44 => ⟨4, 4, 39, 78, 131072, 95232, 80, 32, 18, 6⟩
  | .mlDsa65 => ⟨6, 5, 49, 196, 524288, 261888, 55, 48, 20, 4⟩
  | .mlDsa87 => ⟨8, 7, 60, 120, 524288, 261888, 75, 64, 20, 4⟩

def Variant.keySize (variant : Variant) : Nat :=
  32 + variant.parameters.k * 320

def Variant.signatureSize (variant : Variant) : Nat :=
  let p := variant.parameters
  p.challengeBytes + p.l * 32 * p.zBits + p.omega + p.k

private abbrev Poly := Array Nat
private def q : Nat := 8380417

private def bytesAt (bytes : ByteArray) (offset size : Nat) : ByteArray :=
  ⟨(Array.range size).map fun i => bytes[offset + i]!⟩

-- Encoded coefficients occupy consecutive little-endian bit strings.
private def unpack (bytes : ByteArray) (offset width : Nat) : Poly :=
  (Array.range 256).map fun i =>
    let bit := i * width
    let atByte := offset + bit / 8
    let word := bytes[atByte]!.toNat + 256 * bytes[atByte + 1]!.toNat +
      (if bit % 8 + width > 16 then 65536 * bytes[atByte + 2]!.toNat else 0)
    (word >>> (bit % 8)) &&& ((1 <<< width) - 1)

private def pack (coefficients : Poly) (width : Nat) : ByteArray := Id.run do
  let mut output := ByteArray.emptyWithCapacity (coefficients.size * width / 8)
  let mut pending := 0
  let mut bits := 0
  for coefficient in coefficients do
    pending := pending ||| (coefficient <<< bits)
    bits := bits + width
    if bits ≥ 8 then
      output := output.push (UInt8.ofNat pending)
      pending := pending >>> 8
      bits := bits - 8
  return output

structure Signature where
  challenge : ByteArray
  z : Array Poly
  hint : Array (Array Bool)

private def decodeHints (p : Parameters) (bytes : ByteArray)
    (offset : Nat) : Option (Array (Array Bool)) := do
  let mut hints := #[]
  let mut start := 0
  for row in [:p.k] do
    let stop := bytes[offset + p.omega + row]!.toNat
    if stop < start || stop > p.omega then return ← none
    let mut hint := Array.replicate 256 false
    for slot in [start:stop] do
      let index := bytes[offset + slot]!.toNat
      if slot > start && index ≤ bytes[offset + slot - 1]!.toNat then return ← none
      hint := hint.set! index true
    hints := hints.push hint
    start := stop
  for slot in [start:p.omega] do
    if bytes[offset + slot]! != 0 then return ← none
  return hints

private def decodeSignatureBody (p : Parameters) (bytes : ByteArray) : Option Signature := do
  let chunkSize := 32 * p.zBits
  let encodedZ := (Array.range p.l).map fun i =>
    unpack bytes (p.challengeBytes + i * chunkSize) p.zBits
  let hint ← decodeHints p bytes (p.challengeBytes + p.l * chunkSize)
  -- The encoded coefficient is gamma1 - z, so this open interval is equivalent
  -- to the FIPS 204 bound |z| < gamma1 - beta.
  if encodedZ.any (fun poly => poly.any (fun x => x ≤ p.beta || x ≥ 2 * p.gamma1 - p.beta)) then
    none
  else
    let z := encodedZ.map fun poly => poly.map fun x => (q + p.gamma1 - x) % q
    some ⟨bytesAt bytes 0 p.challengeBytes, z, hint⟩

/-- The native decoder rejects wrong lengths, noncanonical hints, and out-of-bound z. -/
def decodeSignature (variant : Variant) (bytes : ByteArray) : Option Signature :=
  if bytes.size = variant.signatureSize then decodeSignatureBody variant.parameters bytes else none

theorem decode_signature_wrong_size (variant : Variant) (bytes : ByteArray)
    (wrongSize : bytes.size ≠ variant.signatureSize) : decodeSignature variant bytes = none := by
  simp [decodeSignature, wrongSize]

private def twiddles : Array Nat := Id.run do
  let mut powers := #[1]
  for i in [:255] do
    powers := powers.push (powers[i]! * 1753 % q)
  return (Array.range 256).map fun i =>
    let reversed := (List.range 8).foldl (fun value bit => 2 * value + ((i >>> bit) &&& 1)) 0
    powers[reversed]!

/-- FIPS 204 Algorithms 41 and 42, using the bit-reversed powers of 1753. -/
private def transform (inverse : Bool) (poly : Poly) : Poly := Id.run do
  let mut w := poly
  let mut m := if inverse then 256 else 0
  for depth in [:8] do
    let stride := 1 <<< (if inverse then depth else 7 - depth)
    for group in [:128 / stride] do
      let start := group * 2 * stride
      m := if inverse then m - 1 else m + 1
      let zeta := twiddles[m]!
      for j in [start:start + stride] do
        let a := w[j]!
        let b := w[j + stride]!
        if inverse then
          w := (w.set! j ((a + b) % q)).set! (j + stride) ((q - zeta) * (q + a - b) % q)
        else
          let t := zeta * b % q
          w := (w.set! j ((a + t) % q)).set! (j + stride) ((q + a - t) % q)
  return if inverse then w.map (fun coeff => 8347681 * coeff % q) else w

-- Rejections consume XOF output until the polynomial is full. The least fixed
-- point represents nontermination with none in the Lean model.
private def rejectionSample (stream : Shake.Stream) (poly : Poly) : Option Poly :=
  if poly.size = 256 then some poly
  else
    let (b0, stream) := stream.next
    let (b1, stream) := stream.next
    let (b2, stream) := stream.next
    let candidate := b0.toNat + 256 * b1.toNat + 65536 * (b2.toNat &&& 127)
    rejectionSample stream (if candidate < q then poly.push candidate else poly)
partial_fixpoint

private def sampleMatrixEntry (rho : ByteArray) (row col : Nat) : Option Poly :=
  rejectionSample (Shake.start .shake128 ((rho.push (UInt8.ofNat col)).push (UInt8.ofNat row))) #[]

private def sampleBallAux (signs : ByteArray) (tau i : Nat)
    (stream : Shake.Stream) (poly : Poly) : Option Poly :=
  if i = 256 then some poly
  else
    let (byte, rest) := stream.next
    let j := byte.toNat
    if j > i then sampleBallAux signs tau i rest poly
    else
      let bit := i + tau - 256
      let isNegative := ((signs[bit / 8]!.toNat >>> (bit % 8)) &&& 1) = 1
      let poly := (poly.set! i poly[j]!).set! j (if isNegative then q - 1 else 1)
      sampleBallAux signs tau (i + 1) rest poly
partial_fixpoint

private def sampleBall (challenge : ByteArray) (tau : Nat) : Option Poly :=
  let (signs, stream) := (Shake.start .shake256 challenge).take 8
  sampleBallAux signs tau (256 - tau) stream (Array.replicate 256 0)

private def useHint (gamma2 : Nat) (hint : Bool) (r : Nat) : Nat :=
  let modulus := 2 * gamma2
  let m := (q - 1) / modulus
  let rounded := (r + gamma2 - 1) / modulus
  let high := if rounded = m then 0 else rounded
  let lowPositive := rounded ≠ m && r > rounded * modulus
  if hint then (high + (if lowPositive then 1 else m - 1)) % m else high

/-- Recover the encoded high bits of A*z − c*t1*2^13 using the decoded hint. -/
def recoverHighBits (variant : Variant) (key : ByteArray)
    (signature : Signature) : Option ByteArray := do
  let p := variant.parameters
  let rho := bytesAt key 0 32
  let challenge ← sampleBall signature.challenge p.tau
  let challengeNtt := transform false challenge
  let zNtt := signature.z.map (transform false)
  let mut encoded := ByteArray.emptyWithCapacity (32 * p.k * p.w1Bits)
  for row in [:p.k] do
    let t1 := unpack key (32 + 320 * row) 10
    let t1Ntt := transform false (t1.map (· * 8192))
    let mut w := Array.replicate 256 0
    for col in [:p.l] do
      let entry ← sampleMatrixEntry rho row col
      w := (Array.range 256).map fun i => (w[i]! + entry[i]! * zNtt[col]![i]!) % q
    w := (Array.range 256).map fun i =>
      (q + w[i]! - (challengeNtt[i]! * t1Ntt[i]! % q)) % q
    let normal := transform true w
    let high := (Array.range 256).map fun i =>
      useHint p.gamma2 signature.hint[row]![i]! normal[i]!
    encoded := encoded ++ pack high p.w1Bits
  return encoded

/-- FIPS 204 message representative for the pure ML-DSA external interface. -/
def messageRepresentative (key message context : ByteArray) : ByteArray :=
  let tr := Shake.xof .shake256 key 64
  let prefixed := (tr.push 0).push (UInt8.ofNat context.size)
  Shake.xof .shake256 (prefixed ++ context ++ message) 64

/-- FIPS 204 Algorithm 8 after native signature decoding has checked the z bound. -/
def verifyDecoded (variant : Variant) (key message context : ByteArray)
    (signature : Signature) : Bool :=
  match recoverHighBits variant key signature with
  | none => false
  | some high =>
    let mu := messageRepresentative key message context
    signature.challenge == Shake.xof .shake256 (mu ++ high) variant.parameters.challengeBytes

theorem verify_decoded_iff (variant : Variant) (key message context : ByteArray) (sig : Signature) :
    verifyDecoded variant key message context sig = true ↔
      ∃ high, recoverHighBits variant key sig = some high ∧
        sig.challenge = Shake.xof .shake256
          (messageRepresentative key message context ++ high) variant.parameters.challengeBytes := by
  cases recovered : recoverHighBits variant key sig <;> simp [verifyDecoded, recovered]

/-- FIPS 204 Algorithm 3, pure ML-DSA with a context of at most 255 bytes. -/
def verify (variant : Variant) (key message signature context : ByteArray) : Bool :=
  if key.size ≠ variant.keySize then false
  else match decodeSignature variant signature with
       | none => false
       | some sig => context.size ≤ 255 && verifyDecoded variant key message context sig

theorem verify_iff (variant : Variant) (key message signature context : ByteArray) :
    verify variant key message signature context = true ↔
      key.size = variant.keySize ∧ context.size ≤ 255 ∧
      ∃ decoded, decodeSignature variant signature = some decoded ∧
        verifyDecoded variant key message context decoded = true := by
  by_cases keySize : key.size = variant.keySize
  · cases decoded : decodeSignature variant signature <;> simp [verify, keySize, decoded]
  · simp [verify, keySize]

end SorobanLean.Host.MlDsa
