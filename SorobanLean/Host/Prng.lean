import SorobanLean.Host.Sha256
import SorobanLean.Host.Error
import SorobanLean.ProofAudit

/-! Protocol 30 frame-local PRNG. The embedding supplies the initial seed.
The word position follows rand_chacha 0.3.1, including discarded bytes in
partial words. Sampling exhaustion is a model limit, never a host failure. -/
namespace SorobanLean.Host.Prng

private def rot (x n : UInt32) := (x <<< n) ||| (x >>> (32 - n))
private def quarter (s : Array UInt32) (i j k l : Nat) : Array UInt32 :=
  let a := s[i]! + s[j]!
  let d := rot (s[l]! ^^^ a) 16
  let c := s[k]! + d
  let b := rot (s[j]! ^^^ c) 12
  let a := a + b
  let d := rot (d ^^^ a) 8
  let c := c + d
  let b := rot (b ^^^ c) 7
  (((s.set! i a).set! j b).set! k c).set! l d

private def doubleRound (s : Array UInt32) :=
  s |> (quarter · 0 4 8 12) |> (quarter · 1 5 9 13) |> (quarter · 2 6 10 14) |>
    (quarter · 3 7 11 15) |> (quarter · 0 5 10 15) |> (quarter · 1 6 11 12) |>
    (quarter · 2 7 8 13) |> (quarter · 3 4 9 14)

structure State where
  key : Vector UInt8 32
  position : Nat := 0

def block (key : Vector UInt8 32) (counter : Nat) : Array UInt32 :=
  let words := (List.range 8).map fun i =>
    (Endian.assembleLE ((key.toList.drop (i*4)).take 4 |>.map UInt8.toBitVec)).toUInt32
  let initial := #[0x61707865,0x3320646e,0x79622d32,0x6b206574] ++ words.toArray ++
    #[counter.toUInt32, (counter / 2^32).toUInt32, 0, 0]
  let output := (List.range 10).foldl (fun s _ => doubleRound s) initial
  initial.zipWith (· + ·) output

private def word (s : State) (i : Nat) :=
  let pos := s.position + i
  (block s.key (pos / 16))[pos % 16]!

private def pad (v : UInt8) : ByteArray :=
  let salt := Sha256.digest "Public Global Stellar Network ; September 2015".toUTF8
  ⟨(salt.data ++ Array.replicate 32 0).map (· ^^^ v)⟩

def reseed (seed : ByteArray) : Except HostError State :=
  if seed.size = 32 then
    .ok ⟨Sha256.digestVector (pad 0x5c ++ Sha256.digest (pad 0x36 ++ seed)), 0⟩
  else .error (.hostError 8 9)

def bytesNew (s : State) (len : UInt32) : ByteArray × State :=
  let n := (len.toNat + 3) / 4
  let bytes := (List.range n).flatMap fun i =>
    (Endian.disassembleLE (word s i).toNat 4).map UInt8.ofBitVec
  (⟨(bytes.take len.toNat).toArray⟩, {s with position := s.position + n})

theorem consumed (s : State) (len : UInt32) :
    (bytesNew s len).2.position = s.position + (len.toNat + 3) / 4 := rfl

theorem size (s : State) (len : UInt32) :
    (bytesNew s len).1.size = len.toNat := by
  have sum (xs : List Nat) : (xs.map (fun _ => 4)).sum = xs.length * 4 := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]; omega
  simp [bytesNew, ByteArray.size, List.length_flatMap, sum]
  omega

/-- Child frames take 32 fresh bytes directly, without applying HMAC a second time. -/
def child (s : State) : State × State :=
  let r := bytesNew s 32
  (⟨⟨r.1.data, size s 32⟩, 0⟩, r.2)

private def sample (wide : Bool) (width : Nat) : Nat → State → Option (Nat × State)
  | 0, _ => none
  | fuel + 1, s =>
    let base := if wide then 2^64 else 2^32
    let x := (word s 0).toNat + (if wide then (word s 1).toNat * 2^32 else 0)
    let next := {s with position := s.position + if wide then 2 else 1}
    let limit := if wide then base - base % width else width * 2^(31 - width.log2)
    if x * width % base < limit then some (x * width / base, next)
    else sample wide width fuel next

private theorem sample_lt {wide : Bool} {width fuel i : Nat} {s t : State}
    (positive : 0 < width) (ok : sample wide width fuel s = some (i, t)) :
    i < width := by
  induction fuel generalizing s with
  | zero => simp [sample] at ok
  | succ fuel ih =>
    rw [sample] at ok
    cases wide <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at ok
    all_goals
      split at ok
      · cases ok
        apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
        rw [Nat.mul_comm width]
        apply Nat.mul_lt_mul_of_pos_right _ positive
        have := (word s 0).toNat_lt
        have := (word s 1).toNat_lt
        omega
      · exact ih ok

def inclusive (s : State) (lo hi : UInt64) (fuel : Nat) :
    Except HostError (Option (UInt64 × State)) :=
  if lo > hi then .error .invalidValue
  else .ok ((sample true (hi.toNat - lo.toNat + 1) fuel s).map fun (i,t) => (lo+i.toUInt64,t))

/-- Every successful bounded draw lies in its inclusive interval, including
the full UInt64 domain. Rejection sampling can separately run out of fuel. -/
theorem inclusive_bounds {s t : State} {lo hi n : UInt64} {fuel : Nat}
    (ok : inclusive s lo hi fuel = .ok (some (n, t))) : lo ≤ n ∧ n ≤ hi := by
  unfold inclusive at ok
  split at ok
  · cases ok
  · rename_i ordered
    have order := Nat.le_of_not_gt (mt UInt64.lt_iff_toNat_lt.mpr ordered)
    cases h : sample true (hi.toNat - lo.toNat + 1) fuel s with
    | none => simp [h] at ok
    | some p =>
      obtain ⟨i, next⟩ := p
      have bound := sample_lt (by omega) h
      simp only [h, Option.map_some, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at ok
      rw [← ok.1, UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le, UInt64.toNat_add]
      have := hi.toNat_lt
      change lo.toNat ≤ (lo.toNat + i % 2^64) % 2^64 ∧ (lo.toNat + i % 2^64) % 2^64 ≤ hi.toNat
      rw [Nat.mod_eq_of_lt (show i < 2^64 by omega),
          Nat.mod_eq_of_lt (show lo.toNat + i < 2^64 by omega)]
      omega

def shuffle (s : State) (xs : Array α) (fuel : Nat) : Option (Array α × State) := do
  let mut state := s
  let mut result := xs
  for i in (List.range (xs.size - 1)).reverse do
    let (j, next) ← sample false (i+2) fuel state
    if h : i+1 < result.size ∧ j < result.size then
      result := result.swap (i+1) j h.1 h.2
    else return ← none
    state := next
  return (result, state)

end SorobanLean.Host.Prng
#assert_module_standard_axioms
