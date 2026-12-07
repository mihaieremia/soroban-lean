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

private theorem u256_bin_ofNat {op : Word → Word → Except ArithmeticError Word} {f : Nat → Nat → Nat}
    {P : Nat → Nat → Prop} {a b : Nat} (ha : a < 2^256) (hb : b < 2^256) (hP : P a b)
    (hOp : ∀ lhs rhs, P lhs.toNat rhs.toNat → op lhs rhs = .ok (BitVec.ofNat 256 (f lhs.toNat rhs.toNat))) :
    op (BitVec.ofNat 256 a) (BitVec.ofNat 256 b) = .ok (BitVec.ofNat 256 (f a b)) := by
  simpa only [u256_ofNat_toNat ha, u256_ofNat_toNat hb] using
    hOp (BitVec.ofNat 256 a) (BitVec.ofNat 256 b) (by simpa only [u256_ofNat_toNat ha, u256_ofNat_toNat hb] using hP)

theorem hostQuote_eq_formula (market : Market) (position : Position) (h : valid market position) :
    hostQuote market position = .ok (formula market position) := by
  have hGross := gross_le_assets market position h
  have hFee := fee_le_gross market position h
  have hAssets := market.assets.isLt
  have hMarket := market.shares.isLt
  have hPosition := position.shares.isLt
  have hBps := h.2.2
  have hNumerator := numerator_fits market position
  have hScaled : gross market position * market.feeBps.toNat ≤ gross market position * 10000 :=
    Nat.mul_le_mul_left _ hBps
  have hRounded : gross market position * market.feeBps.toNat + 9999 < 2^256 := by omega
  have calcNumerator := u256_bin_ofNat (op := u256_mul) (f := (· * ·)) (P := (· * · < 2^256))
    (by omega) (by omega) hNumerator fun _ _ => u256_mul_eq_ok
  have calcGross := u256_bin_ofNat (op := u256_div) (f := (· / ·)) (P := fun _ b => b ≠ 0)
    hNumerator (by omega) (Nat.ne_of_gt h.1) fun _ _ => u256_div_eq_ok
  have calcScaled := u256_bin_ofNat (op := u256_mul) (f := (· * ·)) (P := (· * · < 2^256))
    (a := gross market position) (b := market.feeBps.toNat) (by omega) (by omega) (by omega) fun _ _ => u256_mul_eq_ok
  have calcRounded := u256_bin_ofNat (op := u256_add) (f := (· + ·)) (P := (· + · < 2^256))
    (b := 9999) (by omega) (by decide) hRounded fun _ _ => u256_add_eq_ok
  have calcFee := u256_bin_ofNat (op := u256_div) (f := (· / ·)) (P := fun _ b => b ≠ 0)
    (b := 10000) hRounded (by decide) (by decide) fun _ _ => u256_div_eq_ok
  have calcNet := u256_bin_ofNat (op := u256_sub) (f := (· - ·)) (P := fun a b => b ≤ a)
    (a := gross market position) (b := fee market position) (by omega) (by omega) hFee fun _ _ => u256_sub_eq_ok
  simp only [hostQuote, bind, Except.bind, calcNumerator, show _ / _ = gross market position from rfl,
    calcGross, calcScaled, show (9999 : Word) = 9999#256 from rfl, calcRounded,
    show (10000 : Word) = 10000#256 from rfl, show _ / 10000 = fee market position from rfl,
    calcFee, calcNet, pure, Except.pure, formula,
    u256_ofNat_toNat (n := gross market position) (by omega),
    u256_ofNat_toNat (n := fee market position) (by omega),
    u256_ofNat_toNat (n := gross market position - fee market position) (by omega),
    u256_ofNat_toNat hNumerator]

theorem quote_fields_fit (market : Market) (position : Position) (h : valid market position) :
    (formula market position).gross < 2^128 ∧ (formula market position).fee < 2^128 ∧
      (formula market position).net < 2^128 ∧ (formula market position).numerator < 2^256 := by
  have hGross := Nat.lt_of_le_of_lt (gross_le_assets market position h) market.assets.isLt
  exact ⟨hGross, Nat.lt_of_le_of_lt (fee_le_gross market position h) hGross,
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) hGross, numerator_fits market position⟩

end VaultQuote
