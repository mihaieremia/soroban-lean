import SorobanLean.Host.ChaCha20

namespace SorobanLean.Host.PrngSampling

open ChaCha20 (Rng nextU32 nextU64)

inductive Error where
  | invalidRange
  | exhausted
  deriving DecidableEq, Repr

private def draw32 (rng : Rng) : Nat × Rng :=
  let result := nextU32 rng
  (result.1.toNat, result.2)

private def draw64 (rng : Rng) : Nat × Rng :=
  let result := nextU64 rng
  (result.1.toNat, result.2)

private theorem draw32_lt (rng : Rng) : (draw32 rng).1 < 2 ^ 32 := by
  simp only [draw32]
  exact UInt32.toNat_lt (nextU32 rng).1

private theorem draw64_lt (rng : Rng) : (draw64 rng).1 < 2 ^ 64 := by
  simp only [draw64]
  exact UInt64.toNat_lt (nextU64 rng).1

/-- One widening-multiply attempt in the pinned rand 0.8.5 integer sampler. -/
def attempt (width range zone word : Nat) : Option Nat :=
  let product := word * range
  if product % width ≤ zone then some (product / width) else none

/-- The finite prefix of the rejection loop. Fuel counts available draws. -/
private def sampleOffset (draw : Rng → Nat × Rng) (width range zone : Nat) :
    Nat → Rng → Except Error (Nat × Rng)
  | 0, _ => .error .exhausted
  | fuel + 1, rng =>
    let (word, after) := draw rng
    match attempt width range zone word with
    | some index => .ok (index, after)
    | none => sampleOffset draw width range zone fuel after

private theorem attempt_lt_range {width range zone word index : Nat}
    (hr : 0 < range) (hw : word < width) (h : attempt width range zone word = some index) :
    index < range := by
  dsimp [attempt] at h
  split at h
  · have he := Option.some.inj h
    rw [← he]
    exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right hw hr)
  · contradiction

private theorem sampleOffset_lt_range {draw : Rng → Nat × Rng} {width range zone : Nat}
    (hr : 0 < range) (hw : ∀ rng, (draw rng).1 < width) (fuel : Nat) (rng : Rng)
    {index : Nat} {after : Rng} (h : sampleOffset draw width range zone fuel rng = .ok (index, after)) :
    index < range := by
  induction fuel generalizing rng with
  | zero => simp [sampleOffset] at h
  | succ fuel ih =>
    simp only [sampleOffset] at h
    cases hd : draw rng with
    | mk word next =>
      rw [hd] at h
      cases hm : attempt width range zone word with
      | none =>
        rw [hm] at h
        exact ih next h
      | some result =>
        rw [hm] at h
        have he : result = index := congrArg Prod.fst (Except.ok.inj h)
        subst result
        have hword := hw rng
        rw [hd] at hword
        exact attempt_lt_range hr hword hm

/-- Host Uniform::from(lo..=hi).sample, using the exact modulus rejection zone. -/
def inclusive (fuel : Nat) (rng : Rng) (lo hi : UInt64) : Except Error (UInt64 × Rng) :=
  if hi < lo then .error .invalidRange
  else
    let width := 2 ^ 64
    let range := hi.toNat - lo.toNat + 1
    if range = width then
      if fuel = 0 then .error .exhausted else .ok (nextU64 rng)
    else
      match sampleOffset draw64 width range (width - 1 - width % range) fuel rng with
      | .error err => .error err
      | .ok (index, after) => .ok (UInt64.ofNat (lo.toNat + index), after)

@[simp] theorem inclusive_reversed (fuel : Nat) (rng : Rng) (lo hi : UInt64) (h : hi < lo) :
    inclusive fuel rng lo hi = .error .invalidRange := by simp [inclusive, h]

@[simp] theorem inclusive_full (fuel : Nat) (rng : Rng) :
    inclusive (fuel + 1) rng 0 0xffffffffffffffff = .ok (nextU64 rng) := by
  simp [inclusive]

theorem inclusive_bounds (fuel : Nat) (rng after : Rng) (lo hi value : UInt64)
    (h : inclusive fuel rng lo hi = .ok (value, after)) : lo ≤ value ∧ value ≤ hi := by
  have hiBound := hi.toNat_lt
  have valueBound := value.toNat_lt
  simp only [UInt64.le_iff_toNat_le]
  by_cases reversed : hi < lo
  · simp [inclusive, reversed] at h
  · have ordered : lo.toNat ≤ hi.toNat := by
      simpa only [UInt64.lt_iff_toNat_lt, Nat.not_lt] using reversed
    let range := hi.toNat - lo.toNat + 1
    by_cases full : range = 2 ^ 64
    · dsimp [range] at full
      omega
    · simp only [inclusive, ite_eq_right reversed] at h
      change (if range = 2 ^ 64 then _ else _) = _ at h
      rw [ite_eq_right full] at h
      cases hs : sampleOffset draw64 (2 ^ 64) range (2 ^ 64 - 1 - 2 ^ 64 % range) fuel rng with
      | error err =>
        rw [hs] at h
        cases h
      | ok result =>
        rcases result with ⟨index, next⟩
        rw [hs] at h
        have indexBound := sampleOffset_lt_range (by dsimp [range]; omega) draw64_lt fuel rng hs
        dsimp [range] at indexBound
        have totalBound : lo.toNat + index < 2 ^ 64 := by omega
        have he : value = UInt64.ofNat (lo.toNat + index) :=
          (congrArg Prod.fst (Except.ok.inj h)).symm
        rw [he, UInt64.toNat_ofNat', Nat.mod_eq_of_lt totalBound]
        omega

/-- SliceRandom uses gen_range(0..bound), whose single-use zone is computed
with leading zeros. For a positive bound, its bit width is Nat.log2 bound + 1. -/
private def shuffleIndex (fuel : Nat) (rng : Rng) (bound : Nat) : Except Error (Nat × Rng) :=
  let zone bits := bound * 2 ^ (bits - (bound.log2 + 1)) - 1
  if bound ≤ 0xffffffff then sampleOffset draw32 (2 ^ 32) bound (zone 32) fuel rng
  else sampleOffset draw64 (2 ^ 64) bound (zone 64) fuel rng

private theorem shuffleIndex_lt (fuel : Nat) (rng : Rng) (bound : Nat) (hb : 0 < bound)
    {index : Nat} {after : Rng} (h : shuffleIndex fuel rng bound = .ok (index, after)) :
    index < bound := by
  dsimp only [shuffleIndex] at h
  split at h
  · exact sampleOffset_lt_range (draw := draw32) (width := 2 ^ 32) hb
      draw32_lt fuel rng h
  · exact sampleOffset_lt_range (draw := draw64) (width := 2 ^ 64) hb
      draw64_lt fuel rng h

private def shuffleFrom (fuel : Nat) :
    (i : Nat) → Rng → (values : Array α) → i < values.size → Except Error (Array α × Rng)
  | 0, rng, values, _ => .ok (values, rng)
  | i + 1, rng, values, hi =>
    match h : shuffleIndex fuel rng (i + 2) with
    | .error error => .error error
    | .ok (index, after) =>
      have hindex := shuffleIndex_lt fuel rng (i + 2) (by omega) h
      let swapped := values.swap (i + 1) index hi (by omega)
      shuffleFrom fuel i after swapped (by simp only [swapped, Array.size_swap]; omega)
termination_by structural i => i

private theorem shuffleFrom_perm (fuel i : Nat) (rng : Rng) (values : Array α)
    (fits : i < values.size) (after : Rng) (result : Array α)
    (sampled : shuffleFrom fuel i rng values fits = .ok (result, after)) :
    result.Perm values := by
  induction i generalizing rng values with
  | zero =>
    exact Array.Perm.of_eq (congrArg Prod.fst (Except.ok.inj sampled)).symm
  | succ i ih =>
    rw [shuffleFrom] at sampled
    split at sampled
    · contradiction
    · apply (ih _ _ _ sampled).trans
      apply Array.swap_perm

/-- Fisher-Yates in native order. The array bound models a 64-bit usize.
Fuel is available independently for each index selection. -/
def shuffle (fuel : Nat) (rng : Rng) (values : Array α) : Except Error (Array α × Rng) :=
  if h : values.size = 0 then .ok (values, rng)
  else if 2 ^ 64 ≤ values.size then .error .invalidRange
  else shuffleFrom fuel (values.size - 1) rng values (by omega)

theorem shuffle_perm (fuel : Nat) (rng after : Rng) (values result : Array α)
    (sampled : shuffle fuel rng values = .ok (result, after)) : result.Perm values := by
  unfold shuffle at sampled
  split at sampled
  · exact Array.Perm.of_eq (congrArg Prod.fst (Except.ok.inj sampled)).symm
  · split at sampled
    · contradiction
    · exact shuffleFrom_perm fuel _ rng values _ after result sampled

end SorobanLean.Host.PrngSampling
