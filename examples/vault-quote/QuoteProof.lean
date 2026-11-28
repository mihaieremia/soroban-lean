import SorobanLean.Host.Math

namespace VaultQuote

open SorobanLean.Host.Math

structure Market where
  assets : BitVec 128
  feeBps : BitVec 32
  shares : BitVec 128

structure Position where
  shares : BitVec 128

structure Quote where
  gross : Nat
  fee : Nat
  net : Nat
  numerator : Nat
  deriving DecidableEq, Repr

def valid (market : Market) (position : Position) : Prop :=
  0 < market.shares.toNat ∧ position.shares.toNat ≤ market.shares.toNat ∧
    market.feeBps.toNat ≤ 10000

instance (market : Market) (position : Position) : Decidable (valid market position) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def gross (market : Market) (position : Position) : Nat :=
  position.shares.toNat * market.assets.toNat / market.shares.toNat

def fee (market : Market) (position : Position) : Nat :=
  (gross market position * market.feeBps.toNat + 9999) / 10000

def formula (market : Market) (position : Position) : Quote :=
  ⟨gross market position, fee market position, gross market position - fee market position,
    position.shares.toNat * market.assets.toNat⟩

def hostQuote (market : Market) (position : Position) : Except ArithmeticError Quote := do
  let shares := BitVec.ofNat 256 market.shares.toNat
  let assets := BitVec.ofNat 256 market.assets.toNat
  let positionShares := BitVec.ofNat 256 position.shares.toNat
  let feeBps := BitVec.ofNat 256 market.feeBps.toNat
  let numerator ← u256_mul positionShares assets
  let gross ← u256_div numerator shares
  let feeNumerator ← u256_mul gross feeBps
  let roundedFeeNumerator ← u256_add feeNumerator 9999
  let fee ← u256_div roundedFeeNumerator 10000
  let net ← u256_sub gross fee
  return ⟨gross.toNat, fee.toNat, net.toNat, numerator.toNat⟩

theorem numerator_fits (market : Market) (position : Position) :
    position.shares.toNat * market.assets.toNat < 2^256 := by
  have a := position.shares.isLt
  have b := market.assets.isLt
  have bound : position.shares.toNat * market.assets.toNat < 2^128 * 2^128 :=
    Nat.mul_lt_mul_of_lt_of_lt a b
  simpa [← Nat.pow_add] using bound

theorem gross_le_assets (market : Market) (position : Position) (h : valid market position) :
    gross market position ≤ market.assets.toNat := by
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul h.1).mpr
  calc
    position.shares.toNat * market.assets.toNat
      ≤ market.shares.toNat * market.assets.toNat := Nat.mul_le_mul_right _ h.2.1
    _ < (market.assets.toNat + 1) * market.shares.toNat := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm market.shares.toNat]
      exact Nat.lt_add_of_pos_right h.1

theorem gross_rounds_down (market : Market) (position : Position) (h : valid market position) :
    gross market position * market.shares.toNat ≤ position.shares.toNat * market.assets.toNat ∧
      position.shares.toNat * market.assets.toNat <
        (gross market position + 1) * market.shares.toNat := by
  unfold gross
  exact ⟨Nat.div_mul_le_self _ _, (Nat.div_lt_iff_lt_mul h.1).mp (Nat.lt_succ_self _)⟩

theorem fee_le_gross (market : Market) (position : Position) (h : valid market position) :
    fee market position ≤ gross market position := by
  have scaled :
      gross market position * market.feeBps.toNat ≤ gross market position * 10000 :=
    Nat.mul_le_mul_left _ h.2.2
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 10000)).mpr
  rw [Nat.succ_mul]
  omega

theorem fee_rounds_up (market : Market) (position : Position) :
    gross market position * market.feeBps.toNat ≤ fee market position * 10000 ∧
    ∀ lower, lower < fee market position →
      lower * 10000 < gross market position * market.feeBps.toNat := by
  unfold fee
  constructor
  · omega
  · intro lower below
    omega

theorem quote_conservation (market : Market) (position : Position)
    (h : valid market position) :
    (formula market position).net + (formula market position).fee =
      (formula market position).gross :=
  Nat.sub_add_cancel (fee_le_gross market position h)

private theorem observed {operation : Except ArithmeticError Word} {value : Nat}
    (h : operation.map BitVec.toNat = .ok value) : operation = .ok (BitVec.ofNat 256 value) := by
  cases operation with
  | error err => simp [Except.map] at h
  | ok word =>
    have eq : word.toNat = value := by simpa [Except.map] using h
    rw [← eq]
    simp

private theorem widen {n : Nat} (h : n < 2^256) :
    (BitVec.ofNat 256 n).toNat = n := by
  simp [Nat.mod_eq_of_lt h]

private theorem mul_exact {a b : Word} (fits : a.toNat * b.toNat < 2^256) :
    u256_mul a b = .ok (BitVec.ofNat 256 (a.toNat * b.toNat)) :=
  observed (by simp [u256_mul_spec, unsignedRange, fits, arithmeticResult])

private theorem div_exact {a b : Word} (nonzero : b.toNat ≠ 0) :
    u256_div a b = .ok (BitVec.ofNat 256 (a.toNat / b.toNat)) :=
  observed (by simp [u256_div_spec, nonzero])

private theorem add_exact {a b : Word} (fits : a.toNat + b.toNat < 2^256) :
    u256_add a b = .ok (BitVec.ofNat 256 (a.toNat + b.toNat)) :=
  observed (by simp [u256_add_spec, unsignedRange, fits, arithmeticResult])

private theorem sub_exact {a b : Word} (ordered : b.toNat ≤ a.toNat) :
    u256_sub a b = .ok (BitVec.ofNat 256 (a.toNat - b.toNat)) :=
  observed (by simp [u256_sub_spec, ordered, arithmeticResult])

theorem hostQuote_eq_formula (market : Market) (position : Position) (h : valid market position) :
    hostQuote market position = .ok (formula market position) := by
  have hGross := gross_le_assets market position h
  have hFee := fee_le_gross market position h
  have hAssets : market.assets.toNat < 2^128 := market.assets.isLt
  have hMarket : market.shares.toNat < 2^128 := market.shares.isLt
  have hPosition : position.shares.toNat < 2^128 := position.shares.isLt
  have hBps := h.2.2
  have hShares := Nat.ne_of_gt h.1
  have hNumerator := numerator_fits market position
  have hScaled : gross market position * market.feeBps.toNat ≤ gross market position * 10000 :=
    Nat.mul_le_mul_left _ hBps
  have hRounded : gross market position * market.feeBps.toNat + 9999 < 2^256 := by omega
  have dAssets := widen (n := market.assets.toNat) (by omega)
  have dMarket := widen (n := market.shares.toNat) (by omega)
  have dPosition := widen (n := position.shares.toNat) (by omega)
  have dBps := widen (n := market.feeBps.toNat) (by omega)
  have dNumerator := widen hNumerator
  have dGross := widen (n := gross market position) (by omega)
  have dFee := widen (n := fee market position) (by omega)
  have dNet := widen (n := gross market position - fee market position) (by omega)
  have dScaled := widen (n := gross market position * market.feeBps.toNat) (by omega)
  have dRounded := widen hRounded
  have calcNumerator :
      u256_mul (BitVec.ofNat 256 position.shares.toNat) (BitVec.ofNat 256 market.assets.toNat) =
        .ok (BitVec.ofNat 256 (position.shares.toNat * market.assets.toNat)) := by
    simpa only [dPosition, dAssets] using
      (mul_exact (a := BitVec.ofNat 256 position.shares.toNat)
        (b := BitVec.ofNat 256 market.assets.toNat) (by simpa only [dPosition, dAssets] using hNumerator))
  have calcGross :
      u256_div (BitVec.ofNat 256 (position.shares.toNat * market.assets.toNat))
        (BitVec.ofNat 256 market.shares.toNat) = .ok (BitVec.ofNat 256 (gross market position)) := by
    simpa only [dNumerator, dMarket, gross] using
      (div_exact (a := BitVec.ofNat 256 (position.shares.toNat * market.assets.toNat))
        (b := BitVec.ofNat 256 market.shares.toNat) (by simpa only [dMarket] using hShares))
  have calcScaled :
      u256_mul (BitVec.ofNat 256 (gross market position)) (BitVec.ofNat 256 market.feeBps.toNat) =
        .ok (BitVec.ofNat 256 (gross market position * market.feeBps.toNat)) := by
    simpa only [dGross, dBps] using
      (mul_exact (a := BitVec.ofNat 256 (gross market position))
        (b := BitVec.ofNat 256 market.feeBps.toNat) (by rw [dGross, dBps]; omega))
  have calcRounded :
      u256_add (BitVec.ofNat 256 (gross market position * market.feeBps.toNat)) 9999 =
        .ok (BitVec.ofNat 256 (gross market position * market.feeBps.toNat + 9999)) := by
    have offset : (9999 : Word).toNat = 9999 := by decide
    simpa only [dScaled, offset] using
      (add_exact (a := BitVec.ofNat 256 (gross market position * market.feeBps.toNat))
        (b := 9999) (by simpa only [dScaled, offset] using hRounded))
  have calcFee :
      u256_div (BitVec.ofNat 256 (gross market position * market.feeBps.toNat + 9999)) 10000 =
        .ok (BitVec.ofNat 256 (fee market position)) := by
    have divisor : (10000 : Word).toNat = 10000 := by decide
    simpa only [dRounded, divisor, fee] using
      (div_exact (a := BitVec.ofNat 256 (gross market position * market.feeBps.toNat + 9999))
        (b := 10000) (by decide))
  have calcNet :
      u256_sub (BitVec.ofNat 256 (gross market position)) (BitVec.ofNat 256 (fee market position)) =
        .ok (BitVec.ofNat 256 (gross market position - fee market position)) := by
    simpa only [dGross, dFee] using
      (sub_exact (a := BitVec.ofNat 256 (gross market position))
        (b := BitVec.ofNat 256 (fee market position)) (by simpa only [dGross, dFee] using hFee))
  simp only [hostQuote, bind, Except.bind, calcNumerator, calcGross, calcScaled, calcRounded,
    calcFee, calcNet, pure, Except.pure, dGross, dFee, dNet, dNumerator, formula]

theorem quote_fields_fit (market : Market) (position : Position) (h : valid market position) :
    (formula market position).gross < 2^128 ∧ (formula market position).fee < 2^128 ∧
      (formula market position).net < 2^128 ∧ (formula market position).numerator < 2^256 := by
  have hGross := Nat.lt_of_le_of_lt (gross_le_assets market position h) market.assets.isLt
  exact ⟨hGross, Nat.lt_of_le_of_lt (fee_le_gross market position h) hGross,
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) hGross, numerator_fits market position⟩

end VaultQuote
