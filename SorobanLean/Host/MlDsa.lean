import SorobanLean.Host.Shake
import SorobanLean.Host.Error
import SorobanLean.ProofAudit

/-!
Decoded Protocol 30 ML-DSA verification. Based on soroban-env-host 30.0.0
crypto/ml_dsa.rs and the FIPS 204 algorithms in ml-dsa 0.1.2. The result
models externally observable success or Crypto/InvalidInput, assuming valid
byte objects, sufficient budget and successful allocation. Diagnostics,
charge ordering and side channels are outside this model.

Rejection sampling has an explicit computational bound. Exhaustion returns
none (no conclusion), never a forged host error or a successful verification.
-/

namespace SorobanLean.Host.MlDsa

inductive Variant where
  | dsa44 | dsa65 | dsa87

private structure Params where
  k : Nat
  l : Nat
  tau : Nat
  beta : Nat
  omega : Nat
  challengeBytes : Nat
  zBits : Nat
  wBits : Nat
  highModulus : Nat

private def params : Variant → Params
  | .dsa44 => ⟨4,4,39,78,80,32,18,6,44⟩
  | .dsa65 => ⟨6,5,49,196,55,48,20,4,16⟩
  | .dsa87 => ⟨8,7,60,120,75,64,20,4,16⟩

def keySize (v : Variant) : Nat := 32 + 320 * (params v).k
def sigSize (v : Variant) : Nat :=
  let p := params v
  p.challengeBytes + 32*p.zBits*p.l + p.omega + p.k

private def q := 8380417
private abbrev Poly := Array Nat

/-- Powers of 1753 in 8-bit bit-reversed order. -/
private def zetas : Poly := Id.run do
  let mut out := Array.replicate 256 0
  let mut power := 1
  for i in [:256] do
    let mut rev := 0
    for bit in [:8] do rev := 2*rev + (i >>> bit) % 2
    out := out.set! rev power
    power := power * 1753 % q
  return out

private def transform (a : Poly) (inverse : Bool := false) : Poly := Id.run do
  let mut w := a
  let mut index := if inverse then 255 else 1
  for level in [:8] do
    let len := 2^(if inverse then level else 7-level)
    for block in [:128/len] do
      let z := zetas[index]!
      index := if inverse then index-1 else index+1
      let start := block * 2 * len
      for j in [start:start+len] do
        let x := w[j]!
        let y := w[j+len]!
        if inverse then
          w := w.set! j ((x+y)%q)
          w := w.set! (j+len) ((q-z)*(x+q-y)%q)
        else
          let t := z*y%q
          w := w.set! j ((x+t)%q)
          w := w.set! (j+len) ((x+q-t)%q)
  -- 8347681 is the inverse of 256 modulo q.
  return if inverse then w.map (fun x => x*8347681%q) else w

/-- ExpandA uses column then row as the two little-endian nonce bytes. -/
private def expand (rho : ByteArray) (row col fuel : Nat) : Option Poly := do
  let mut stream := Shake.start .shake128 ((rho.push col.toUInt8).push row.toUInt8)
  let mut out := Array.emptyWithCapacity 256
  for _ in [:fuel] do
    let (a,s₁) := stream.next
    let (b,s₂) := s₁.next
    let (c,s₃) := s₂.next
    stream := s₃
    let n := a.toNat + 256*b.toNat + 65536*(c.toNat%128)
    if n < q then
      out := out.push n
      if out.size == 256 then return out
  none

private def challenge (seed : ByteArray) (tau fuel : Nat) : Option Poly := do
  let (signs,s) := (Shake.start .shake256 seed).take 8
  let mut stream := s
  let mut c := Array.replicate 256 0
  let mut i := 256-tau
  for _ in [:fuel] do
    let (byte,next) := stream.next
    stream := next
    let j := byte.toNat
    if j ≤ i then
      let bit := i + tau - 256
      let negative := (signs[bit/8]!.toNat >>> (bit%8)) % 2 == 1
      c := c.set! i c[j]!
      c := c.set! j (if negative then q-1 else 1)
      i := i+1
      if i == 256 then return c
  none

/-- Widths 10, 18 and 20 with consecutive little-endian fields fit in a
    three-byte window, including any leading bits of the previous field. -/
private def unpack (b : ByteArray) (offset width i : Nat) : Nat :=
  let base := offset + i*width/8
  let a := b[base]!.toNat
  let mid := b[base+1]!.toNat
  let hi := (b.data[base+2]?.getD 0).toNat
  ((a + 256*mid + 65536*hi) >>> (i*width%8)) % (2^width)

private def hints (p : Params) (sig : ByteArray) : Option (Array Bool) := do
  let start := sig.size - p.k - p.omega
  let mut out := Array.replicate (p.k*256) false
  let mut prev := 0
  for row in [:p.k] do
    let stop := sig[start+p.omega+row]!.toNat
    if stop < prev || stop > p.omega then return ← none
    for i in [prev:stop] do
      let col := sig[start+i]!.toNat
      if i > prev && sig[start+i-1]!.toNat ≥ col then return ← none
      out := out.set! (256*row+col) true
    prev := stop
  for i in [prev:p.omega] do
    if sig[start+i]! != 0 then return ← none
  return out

private def response (p : Params) (sig : ByteArray) : Option (Array Poly) := do
  let gamma := 2^(p.zBits-1)
  let mut z := #[]
  for row in [:p.l] do
    let mut poly := Array.emptyWithCapacity 256
    for i in [:256] do
      let t := unpack sig p.challengeBytes p.zBits (256*row+i)
      if t ≤ p.beta || t ≥ 2*gamma-p.beta then return ← none
      poly := poly.push ((gamma+q-t)%q)
    z := z.push (transform poly)
  return z

private def useHint (p : Params) (x : Nat) (hint : Bool) : Nat :=
  let m := p.highModulus
  let step := (q-1)/m
  let r := x%step
  let high := ((x + step/2 - 1)/step)%m
  if !hint then high
  else if r > 0 && r ≤ step/2 then (high+1)%m
  else (high+m-1)%m

private def reconstruct (p : Params) (pk : ByteArray) (z : Array Poly) (c : Poly)
    (h : Array Bool) (fuel : Nat) : Option ByteArray := do
  let rho := pk.extract 0 32
  let mut out := ByteArray.emptyWithCapacity (p.k*32*p.wBits)
  for row in [:p.k] do
    let mut acc := Array.replicate 256 0
    for col in [:p.l] do
      let a ← expand rho row col fuel
      let b := z[col]!
      for i in [:256] do acc := acc.set! i ((acc[i]! + a[i]!*b[i]!)%q)
    let t := transform (Array.ofFn fun i : Fin 256 => 8192*unpack pk 32 10 (256*row+i.val))
    for i in [:256] do acc := acc.set! i ((acc[i]!+q-c[i]!*t[i]!%q)%q)
    let w := transform acc true
    let mut pending := 0
    let mut bits := 0
    for i in [:256] do
      pending := pending + (useHint p w[i]! h[256*row+i]! <<< bits)
      bits := bits+p.wBits
      if bits ≥ 8 then
        out := out.push pending.toUInt8
        pending := pending >>> 8
        bits := bits-8
  return out

def verify (v : Variant) (pk msg sig ctx : ByteArray) (fuel : Nat := 4096) :
    Option (Except HostError Unit) := do
  let bad : Except HostError Unit := .error (.hostError 5 2)
  if pk.size != keySize v || sig.size != sigSize v || ctx.size > 255 then return bad
  let p := params v
  let some h := hints p sig | return bad
  let some z := response p sig | return bad
  let seed := sig.extract 0 p.challengeBytes
  let c ← challenge seed p.tau fuel
  let w ← reconstruct p pk z (transform c) h fuel
  let tr := Shake.xof .shake256 pk 64
  let mu := Shake.xof .shake256 (((tr.push 0).push ctx.size.toUInt8) ++ ctx ++ msg) 64
  if seed == Shake.xof .shake256 (mu ++ w) p.challengeBytes then return .ok ()
  return bad

def verify44 (pk msg sig ctx : ByteArray) := verify .dsa44 pk msg sig ctx
def verify65 (pk msg sig ctx : ByteArray) := verify .dsa65 pk msg sig ctx
def verify87 (pk msg sig ctx : ByteArray) := verify .dsa87 pk msg sig ctx

theorem accepted_shape (v : Variant) (pk msg sig ctx : ByteArray) (fuel : Nat)
    (ok : verify v pk msg sig ctx fuel = some (.ok ())) :
    pk.size = keySize v ∧ sig.size = sigSize v ∧ ctx.size ≤ 255 := by
  by_cases a : pk.size = keySize v
  · by_cases b : sig.size = sigSize v
    · refine ⟨a, b, Nat.le_of_not_gt fun h => ?_⟩
      simp [verify, h] at ok
    · simp [verify, b] at ok
  · simp [verify, a] at ok

theorem zero_fuel_cannot_accept (v : Variant) (pk msg sig ctx : ByteArray) :
    verify v pk msg sig ctx 0 ≠ some (.ok ()) := by
  intro ok
  obtain ⟨a,b,c⟩ := accepted_shape _ _ _ _ _ _ ok
  cases h : hints (params v) sig <;> cases z : response (params v) sig <;>
    simp [verify, a, b, Nat.not_lt_of_le c, h, z, Bind.bind, Option.bind, challenge] at ok

theorem bad_key (v : Variant) (pk msg sig ctx : ByteArray) (fuel : Nat)
    (bad : pk.size ≠ keySize v) :
    verify v pk msg sig ctx fuel = some (.error (.hostError 5 2)) := by
  simp [verify, bad]

end SorobanLean.Host.MlDsa
#assert_module_standard_axioms
