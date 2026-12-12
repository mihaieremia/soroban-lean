import Aeneas
import SorobanLean.SDK.Events
import SorobanLean.SDK.Storage
import SorobanLeanAeneas.Types

/-! # SorobanLean ↔ Aeneas Host Soundness & Stateful Bridge

Proves once—for every client audit importing `SorobanLeanAeneas`—that:
1. Aeneas `I256` and `U256` operations (`add`, `sub`, `mul`, `div`, `rem_euclid`)
   agree bit-for-bit with `SorobanLean.Host.Math` (`i256_*`, `u256_*`), and wide
   half-up rounding `(x * y + d / 2) / d` never overflows for 128-bit inputs.
2. Structured host errors distinguish recoverable `ContractError` / `InvokeError`
   outcomes (`liftHostRecoverable`, `HostOutcome`) from non-recoverable traps.
3. Stateful `&mut Env` / `&mut impl SorobanHost` operations (`requireAuth`,
   `requireAuthForArgs`, `storageHas`/`Get`/`Set`/`Remove`, `extendTtl`,
   `extendInstanceTtl`, `emitEvent`, `ledgerSequence`, `ledgerTimestamp`,
   `currentContractAddress`, `tokenBalance`/`Allowance`/`Transfer`/`TransferFrom`/
   `Mint`/`Burn`, and `invokeContract`/`tryInvokeContract`) translate faithfully
   onto `SorobanLean.Host.LedgerState.State` with unified auth, event
   `inSuccessfulCall` fidelity, and atomic rollback on failure.
-/

namespace SorobanLeanAeneas.HostBridge

open Aeneas Aeneas.Std Result
open SorobanLean.Host
open SorobanLean.SDK

/-! ## 1. I256 Arithmetic Correspondence -/

namespace I256

abbrev MIN : Int := SorobanLeanAeneas.I256.MIN
abbrev MAX : Int := SorobanLeanAeneas.I256.MAX

def checked (v : Int) : Result I256 :=
  if MIN ≤ v ∧ v ≤ MAX then ok v else fail .integerOverflow

def from_i128 (_ : Unit) (i : Std.I128) : Result I256 :=
  ok (i.val : Int)

def to_i128 (v : I256) : Result (Option Std.I128) :=
  ok (IScalar.tryMkOpt .I128 v)

def add (a b : I256) : Result I256 := checked (a + b)
def sub (a b : I256) : Result I256 := checked (a - b)
def mul (a b : I256) : Result I256 := checked (a * b)

def div (a b : I256) : Result I256 :=
  if b = 0 then fail .divisionByZero else checked (Int.tdiv a b)

def rem_euclid (a b : I256) : Result I256 :=
  if b = 0 then fail .divisionByZero
  else if a = MIN ∧ b = -1 then fail .integerOverflow
  else ok (Int.emod a b)

def hostResult (result : Except Math.ArithmeticError Int)
    (error : Error := .integerOverflow) : Result I256 :=
  match result with
  | .ok value => ok value
  | .error .arithDomain => fail error

theorem from_i128_eq_sdk (i : Std.I128) :
    from_i128 () i = ok (SorobanLean.SDK.Int256.I256.from_i128 i.bv).toInt := by
  rw [from_i128, SorobanLean.SDK.Int256.I256.from_i128_spec]
  rfl

private theorem checked_eq_host (value : Int) :
    checked value = hostResult (Math.arithmeticResult (Math.signedRange value)) := by
  unfold checked Math.signedRange
  by_cases fits : SorobanLeanAeneas.I256.InRange value
  · simp [(SorobanLeanAeneas.I256.inRange_iff value).mp fits,
      fits.1, fits.2, Math.arithmeticResult, hostResult]
  · have hOut : ¬ (MIN ≤ value ∧ value ≤ MAX) := fun h => fits ((SorobanLeanAeneas.I256.inRange_iff value).mpr h)
    have hOut' : ¬ (Math.minI256 ≤ value ∧ value < Math.maxI256Exclusive) := fits
    simp [hOut, hOut', Math.arithmeticResult, hostResult]

theorem add_eq_host (lhs rhs : Math.Word) :
    add lhs.toInt rhs.toInt =
      hostResult ((Math.i256_add lhs rhs).map BitVec.toInt) := by
  rw [Math.i256_add_spec]
  exact checked_eq_host _

theorem sub_eq_host (lhs rhs : Math.Word) :
    sub lhs.toInt rhs.toInt =
      hostResult ((Math.i256_sub lhs rhs).map BitVec.toInt) := by
  rw [Math.i256_sub_spec]
  exact checked_eq_host _

theorem mul_eq_host (lhs rhs : Math.Word) :
    mul lhs.toInt rhs.toInt =
      hostResult ((Math.i256_mul lhs rhs).map BitVec.toInt) := by
  rw [Math.i256_mul_spec]
  exact checked_eq_host _

theorem mul_eq_host_of_int (lhs rhs : I256)
    (lhsInRange : Math.minI256 ≤ lhs ∧ lhs < Math.maxI256Exclusive)
    (rhsInRange : Math.minI256 ≤ rhs ∧ rhs < Math.maxI256Exclusive) :
    mul lhs rhs =
      hostResult ((Math.i256_mul (BitVec.ofInt 256 lhs) (BitVec.ofInt 256 rhs)).map BitVec.toInt) := by
  have lhsDecoded := BitVec.toInt_ofInt_eq_self (w := 256) (by decide) lhsInRange.1 lhsInRange.2
  have rhsDecoded := BitVec.toInt_ofInt_eq_self (w := 256) (by decide) rhsInRange.1 rhsInRange.2
  simpa only [lhsDecoded, rhsDecoded] using mul_eq_host (BitVec.ofInt 256 lhs) (BitVec.ofInt 256 rhs)

def divisionError (divisor : Int) : Error :=
  if divisor = 0 then .divisionByZero else .integerOverflow

theorem rem_eq_host (lhs rhs : Math.Word) :
    rem_euclid lhs.toInt rhs.toInt =
      hostResult ((Math.i256_rem_euclid lhs rhs).map BitVec.toInt) (divisionError rhs.toInt) := by
  rw [Math.i256_rem_euclid_spec]
  by_cases zero : rhs.toInt = 0
  · have invalid := (Math.invalidSignedDivision_toInt_iff lhs rhs).mpr (.inl zero)
    simp [rem_euclid, hostResult, divisionError, zero, invalid]
  by_cases overflow : lhs.toInt = MIN ∧ rhs.toInt = -1
  · have invalid := (Math.invalidSignedDivision_toInt_iff lhs rhs).mpr (.inr overflow)
    simp [rem_euclid, hostResult, divisionError, invalid, overflow]
  · have valid : ¬ Math.invalidSignedDivision lhs rhs = true :=
      fun invalid => ((Math.invalidSignedDivision_toInt_iff lhs rhs).mp invalid).elim zero overflow
    simp [rem_euclid, hostResult, zero, valid, overflow]
    rfl

theorem div_eq_host (lhs rhs : Math.Word) :
    div lhs.toInt rhs.toInt =
      hostResult ((Math.i256_div lhs rhs).map BitVec.toInt) (divisionError rhs.toInt) := by
  rw [Math.i256_div_spec]
  by_cases zero : rhs.toInt = 0
  · have invalid := (Math.invalidSignedDivision_toInt_iff lhs rhs).mpr (.inl zero)
    simp [div, hostResult, divisionError, zero, invalid]
  by_cases overflow : lhs.toInt = MIN ∧ rhs.toInt = -1
  · have invalid := (Math.invalidSignedDivision_toInt_iff lhs rhs).mpr (.inr overflow)
    simp [div, checked, hostResult, divisionError, invalid, overflow.1, overflow.2, Int.tdiv_neg]
    decide
  · have valid : ¬ Math.invalidSignedDivision lhs rhs = true :=
      fun invalid => ((Math.invalidSignedDivision_toInt_iff lhs rhs).mp invalid).elim zero overflow
    have noOverflow : lhs ≠ BitVec.intMin 256 ∨ rhs ≠ -1#256 := by
      by_cases smallest : lhs = BitVec.intMin 256
      · exact .inr fun negativeOne =>
          overflow ⟨congrArg BitVec.toInt smallest, congrArg BitVec.toInt negativeOne⟩
      · exact .inl smallest
    have quotient := BitVec.toInt_sdiv_of_ne_or_ne lhs rhs noOverflow
    have lower : MIN ≤ (lhs.sdiv rhs).toInt := BitVec.le_toInt _
    have upper : (lhs.sdiv rhs).toInt ≤ MAX := by
      have bound : (lhs.sdiv rhs).toInt < Math.maxI256Exclusive := BitVec.toInt_lt
      unfold Math.maxI256Exclusive at bound
      unfold MAX SorobanLeanAeneas.I256.MAX Math.maxI256Exclusive
      omega
    simp only [div, ite_eq_right zero, ite_eq_right valid, hostResult,
      ← quotient, checked, ite_eq_left (And.intro lower upper)]

/-! ### Wide I256 Half-Up Rounding Without Overflow -/

def widen (value : BitVec 128) : Math.Word := BitVec.ofInt 256 value.toInt

theorem widened_value (value : BitVec 128) : (widen value).toInt = value.toInt := by
  have lower := BitVec.le_toInt value
  have upper := BitVec.toInt_lt (x := value)
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega

def halfUpHostArithmetic (x y d : BitVec 128) : Except Math.ArithmeticError Math.Word := do
  let product ← Math.i256_mul (widen x) (widen y)
  let shifted ← Math.i256_add product (BitVec.ofInt 256 (d.toInt / 2))
  Math.i256_div shifted (widen d)

def rounded (x y d : BitVec 128) : Int := (x.toInt * y.toInt + d.toInt / 2) / d.toInt

private theorem product_bound (x y : BitVec 128) (hx : 0 ≤ x.toInt) (hy : 0 ≤ y.toInt) :
    0 ≤ x.toInt * y.toInt ∧ x.toInt * y.toInt ≤ (2^127 : Int) * 2^127 := by
  have xBound : x.toInt ≤ (2^127 : Int) := by have := BitVec.toInt_lt (x := x); omega
  have yBound : y.toInt ≤ (2^127 : Int) := by have := BitVec.toInt_lt (x := y); omega
  exact ⟨Int.mul_nonneg hx hy, Int.le_trans (Int.mul_le_mul_of_nonneg_right xBound hy)
    (Int.mul_le_mul_of_nonneg_left yBound (by decide))⟩

theorem host_half_up_total (x y d : BitVec 128)
    (hx : 0 ≤ x.toInt) (hy : 0 ≤ y.toInt) (hd : 0 < d.toInt) :
    ∃ result, halfUpHostArithmetic x y d = .ok result ∧ result.toInt = rounded x y d := by
  have ⟨nonnegative, bound⟩ := product_bound x y hx hy
  have dBound := BitVec.toInt_lt (x := d)
  have prodFits : Math.minI256 ≤ (widen x).toInt * (widen y).toInt ∧
      (widen x).toInt * (widen y).toInt < Math.maxI256Exclusive := by
    rw [widened_value, widened_value]; unfold Math.minI256 Math.maxI256Exclusive; omega
  let product := BitVec.ofInt 256 ((widen x).toInt * (widen y).toInt)
  have hMul := Math.i256_mul_eq_ok prodFits
  have hProd : product.toInt = x.toInt * y.toInt := by
    rw [Math.i256_ofInt_toInt prodFits, widened_value, widened_value]
  have hHalf : (BitVec.ofInt 256 (d.toInt / 2)).toInt = d.toInt / 2 :=
    BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
  have sumFits : Math.minI256 ≤ product.toInt + (BitVec.ofInt 256 (d.toInt / 2)).toInt ∧
      product.toInt + (BitVec.ofInt 256 (d.toInt / 2)).toInt < Math.maxI256Exclusive := by
    rw [hProd, hHalf]; unfold Math.minI256 Math.maxI256Exclusive; omega
  let shifted := BitVec.ofInt 256 (product.toInt + (BitVec.ofInt 256 (d.toInt / 2)).toInt)
  have hAdd := Math.i256_add_eq_ok sumFits
  have hShift : shifted.toInt = x.toInt * y.toInt + d.toInt / 2 := by
    rw [Math.i256_ofInt_toInt sumFits, hProd, hHalf]
  have hDiv := Math.i256_div_eq_ok (lhs := shifted) (rhs := widen d)
    (by rw [widened_value]; omega) (.inr (by rw [widened_value]; omega))
  let quotient := BitVec.ofInt 256 (shifted.toInt.tdiv (widen d).toInt)
  refine ⟨quotient, ?_, ?_⟩
  · unfold halfUpHostArithmetic
    rw [hMul]
    change (do let s ← Math.i256_add product (BitVec.ofInt 256 (d.toInt / 2)); Math.i256_div s (widen d)) = _
    rw [hAdd]
    exact hDiv
  · rw [(Math.i256_div_eq_ok_iff.mp hDiv).2.2, hShift, widened_value,
      Int.tdiv_eq_ediv_of_nonneg (by omega)]
    rfl

end I256

/-! ## 2. U256 Arithmetic Correspondence & Half-Up Rounding -/

namespace U256

abbrev MAX : Nat := SorobanLeanAeneas.U256.MAX

def checked (v : Nat) : Result U256 :=
  if v < 2^256 then ok v else fail .integerOverflow

def from_u128 (_ : Unit) (u : Std.U128) : Result U256 :=
  ok u.val

def to_u128 (v : U256) : Result (Option Std.U128) :=
  ok (UScalar.tryMkOpt .U128 v)

def add (a b : U256) : Result U256 := checked (a + b)

def sub (a b : U256) : Result U256 :=
  if b ≤ a then ok (a - b) else fail .integerOverflow

def mul (a b : U256) : Result U256 := checked (a * b)

def div (a b : U256) : Result U256 :=
  if b = 0 then fail .divisionByZero else ok (a / b)

def rem_euclid (a b : U256) : Result U256 :=
  if b = 0 then fail .divisionByZero else ok (a % b)

def hostResult (result : Except Math.ArithmeticError Nat)
    (error : Error := .integerOverflow) : Result U256 :=
  match result with
  | .ok value => ok value
  | .error .arithDomain => fail error

theorem from_u128_eq_sdk (u : Std.U128) :
    from_u128 () u = ok (SorobanLean.SDK.Int256.U256.from_u128 u.bv).toNat := by
  rw [from_u128, SorobanLean.SDK.Int256.U256.from_u128_spec]
  rfl

private theorem checked_eq_host (value : Nat) :
    checked value = hostResult (Math.arithmeticResult (Math.unsignedRange value)) := by
  unfold checked Math.unsignedRange
  by_cases fits : value < 2^256
  · rw [ite_eq_left fits, ite_eq_left fits]; rfl
  · rw [ite_eq_right fits, ite_eq_right fits]; rfl

theorem add_eq_host (lhs rhs : Math.Word) :
    add lhs.toNat rhs.toNat =
      hostResult ((Math.u256_add lhs rhs).map BitVec.toNat) := by
  rw [Math.u256_add_spec]
  exact checked_eq_host _

theorem sub_eq_host (lhs rhs : Math.Word) :
    sub lhs.toNat rhs.toNat =
      hostResult ((Math.u256_sub lhs rhs).map BitVec.toNat) := by
  rw [Math.u256_sub_spec]
  by_cases ordered : rhs.toNat ≤ lhs.toNat
  · simp [sub, ordered, Math.arithmeticResult, hostResult]
  · simp [sub, ordered, Math.arithmeticResult, hostResult]

theorem mul_eq_host (lhs rhs : Math.Word) :
    mul lhs.toNat rhs.toNat =
      hostResult ((Math.u256_mul lhs rhs).map BitVec.toNat) := by
  rw [Math.u256_mul_spec]
  exact checked_eq_host _

theorem mul_eq_host_of_nat (lhs rhs : U256)
    (lhsInRange : lhs < 2^256) (rhsInRange : rhs < 2^256) :
    mul lhs rhs =
      hostResult ((Math.u256_mul (BitVec.ofNat 256 lhs) (BitVec.ofNat 256 rhs)).map BitVec.toNat) := by
  simpa only [Math.u256_ofNat_toNat lhsInRange, Math.u256_ofNat_toNat rhsInRange] using
    mul_eq_host (BitVec.ofNat 256 lhs) (BitVec.ofNat 256 rhs)

theorem div_eq_host (lhs rhs : Math.Word) :
    div lhs.toNat rhs.toNat =
      hostResult ((Math.u256_div lhs rhs).map BitVec.toNat) .divisionByZero := by
  rw [Math.u256_div_spec]
  by_cases zero : rhs.toNat = 0
  · simp [div, zero, hostResult]
  · simp [div, zero, hostResult]

theorem rem_eq_host (lhs rhs : Math.Word) :
    rem_euclid lhs.toNat rhs.toNat =
      hostResult ((Math.u256_rem_euclid lhs rhs).map BitVec.toNat) .divisionByZero := by
  rw [Math.u256_rem_euclid_spec]
  by_cases zero : rhs.toNat = 0
  · simp [rem_euclid, zero, hostResult]
  · simp [rem_euclid, zero, hostResult]

def widen (value : BitVec 128) : Math.Word := value.setWidth 256

theorem widened_value (value : BitVec 128) : (widen value).toNat = value.toNat :=
  BitVec.toNat_setWidth_of_le (by decide)

def halfUpHostArithmetic (x y d : BitVec 128) : Except Math.ArithmeticError Math.Word := do
  let product ← Math.u256_mul (widen x) (widen y)
  let shifted ← Math.u256_add product (BitVec.ofNat 256 (d.toNat / 2))
  Math.u256_div shifted (widen d)

def rounded (x y d : BitVec 128) : Nat := (x.toNat * y.toNat + d.toNat / 2) / d.toNat

theorem host_half_up_total (x y d : BitVec 128) (hd : 0 < d.toNat) :
    ∃ result, halfUpHostArithmetic x y d = .ok result ∧ result.toNat = rounded x y d := by
  have hx := x.isLt; have hy := y.isLt; have hdBound := d.isLt
  have prodLe : x.toNat * y.toNat ≤ (2^128 - 1) * (2^128 - 1) :=
    Nat.mul_le_mul (Nat.le_pred_of_lt hx) (Nat.le_pred_of_lt hy)
  have prodFits : (widen x).toNat * (widen y).toNat < 2^256 := by
    rw [widened_value, widened_value]; omega
  let product := BitVec.ofNat 256 ((widen x).toNat * (widen y).toNat)
  have hMul := Math.u256_mul_eq_ok prodFits
  have hProd : product.toNat = x.toNat * y.toNat := by
    rw [Math.u256_ofNat_toNat prodFits, widened_value, widened_value]
  have hHalf : (BitVec.ofNat 256 (d.toNat / 2)).toNat = d.toNat / 2 :=
    Math.u256_ofNat_toNat (by omega)
  have sumFits : product.toNat + (BitVec.ofNat 256 (d.toNat / 2)).toNat < 2^256 := by
    rw [hProd, hHalf]; omega
  let shifted := BitVec.ofNat 256 (product.toNat + (BitVec.ofNat 256 (d.toNat / 2)).toNat)
  have hAdd := Math.u256_add_eq_ok sumFits
  have hShift : shifted.toNat = x.toNat * y.toNat + d.toNat / 2 := by
    rw [Math.u256_ofNat_toNat sumFits, hProd, hHalf]
  have hDiv := Math.u256_div_eq_ok (lhs := shifted) (rhs := widen d) (by rw [widened_value]; omega)
  let quotient := BitVec.ofNat 256 (shifted.toNat / (widen d).toNat)
  refine ⟨quotient, ?_, ?_⟩
  · unfold halfUpHostArithmetic
    rw [hMul]
    change (do let s ← Math.u256_add product (BitVec.ofNat 256 (d.toNat / 2)); Math.u256_div s (widen d)) = _
    rw [hAdd]
    exact hDiv
  · rw [(Math.u256_div_eq_ok_iff.mp hDiv).2, hShift, widened_value]
    rfl

end U256

/-! ## 3. Structured Error Lifting & Stateful Host Bridge -/

/-- Lossless host outcome preserving `HostError` (`hostError`, `contractError`, `unsupportedValue`)
without collapsing recoverable contract errors into `.panic`. -/
inductive HostOutcome (α : Type) where
  | ok (val : α)
  | error (err : HostError)
  deriving DecidableEq, Repr

def liftHostOutcome {α : Type} : Except HostError α → HostOutcome α
  | .ok a => .ok a
  | .error err => .error err

theorem liftHostOutcome_contractError {α : Type} (code : UInt32) :
    liftHostOutcome (α := α) (.error (.contractError code)) = .error (.contractError code) := rfl

/-- Recoverable lifting for `try_call` / `try_transfer` boundaries:
recoverable contract/host errors become `Result.ok (.error InvokeError)`, preserving
contract error codes, while non-recoverable host errors (`InternalError`, `Storage/Budget`
`ExceededLimit`, `unsupportedValue`) still abort as `.fail .panic`. -/
def liftHostRecoverable {α : Type} : Except HostError α → Result (Except InvokeError α)
  | .ok a => .ok (.ok a)
  | .error err =>
    match HostError.recoveryCode err with
    | some _ => .ok (.error (InvokeError.ofHostError err))
    | none => .fail .panic

theorem liftHostRecoverable_contractError {α : Type} (code : UInt32) :
    liftHostRecoverable (α := α) (.error (.contractError code)) =
      .ok (.error (.contract code)) := rfl

theorem liftHostRecoverable_nonRecoverable {α : Type} {err : HostError}
    (h : HostError.recoveryCode err = none) :
    liftHostRecoverable (α := α) (.error err) = .fail .panic := by
  simp [liftHostRecoverable, h]

/-- Trapping host lift for non-`try_*` host calls whose Soroban specification panics on error. -/
def liftHost {α : Type} : Except HostError α → Result α
  | .ok a => .ok a
  | .error _ => .fail .panic

def liftStorageError {α : Type} (res : Except SorobanLean.Host.Storage.Error α) : Result α :=
  liftHost (res.mapError HostError.ofStorageError)

def liftLedgerError {α : Type} : Except LedgerContext.Error α → Result α
  | .ok a => .ok a
  | .error _ => .fail .panic

theorem liftHost_ok_iff {α : Type} {res : Except HostError α} {a : α} :
    liftHost res = ok a ↔ res = .ok a := by
  cases res <;> simp [liftHost, Result.fail_eq_vis]

theorem liftStorageError_ok_iff {α : Type}
    {res : Except SorobanLean.Host.Storage.Error α} {a : α} :
    liftStorageError res = ok a ↔ res = .ok a := by
  cases res <;> simp [liftStorageError, liftHost, Except.mapError, Result.fail_eq_vis]

theorem liftHost_env_ok {fn : Except HostError LedgerState.State} {env next : EnvState}
    (h : liftHost (fn.map fun state => { env with state }) = ok next) :
    ∃ st, fn = .ok st ∧ next = { env with state := st } := by
  cases fn with
  | error e => simp [liftHost, Except.map, Result.fail_eq_vis] at h
  | ok st => simp [liftHost, Except.map] at h; exact ⟨st, rfl, h.symm⟩

theorem liftHost_val_env_ok {α : Type} {fn : Except HostError (α × LedgerState.State)}
    {env next : EnvState} {val : α}
    (h : liftHost (fn.map fun (v, state) => (v, { env with state })) = ok (val, next)) :
    ∃ st, fn = .ok (val, st) ∧ next = { env with state := st } := by
  cases fn with
  | error e => simp [liftHost, Except.map, Result.fail_eq_vis] at h
  | ok pair =>
    simp [liftHost, Except.map] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨pair.2, rfl, rfl⟩

theorem liftStorageError_env_ok {fn : Except SorobanLean.Host.Storage.Error LedgerState.Store}
    {env next : EnvState}
    (h : liftStorageError (fn.map fun store => { env with state := { env.state with store } }) = ok next) :
    ∃ store, fn = .ok store ∧ next = { env with state := { env.state with store } } := by
  cases fn with
  | error e => simp [liftStorageError, liftHost, Except.map, Except.mapError, Result.fail_eq_vis] at h
  | ok store => simp [liftStorageError, liftHost, Except.map, Except.mapError] at h; exact ⟨store, rfl, h.symm⟩

/-! ### Authorization (`require_auth` / `require_auth_for_args`) -/

/-- Stateful `require_auth` routed through unified `LedgerState.authorizeAddress`
(`SignedAuthorization` + `DelegatedAccountAuth` when enabled, or `SourceAccountAuth`). -/
def requireAuth (env : EnvState) (who : StellarAsset.Address) : Result EnvState :=
  liftHost ((LedgerState.authorizeAddress env.ctx env.state who.toStrKey .current).map
    fun state => { env with state })

/-- Stateful `require_auth_for_args` routed through unified `LedgerState.authorizeAddress`. -/
def requireAuthForArgs (env : EnvState) (who : StellarAsset.Address)
    (args : List RuntimeVal) : Result EnvState :=
  liftHost ((LedgerState.authorizeAddress env.ctx env.state who.toStrKey (.explicit args)).map
    fun state => { env with state })

theorem requireAuth_preserves_ctx {env next : EnvState} {who : StellarAsset.Address}
    (h : requireAuth env who = ok next) : next.ctx = env.ctx := by
  obtain ⟨_, _, rfl⟩ := liftHost_env_ok h; rfl

theorem requireAuthForArgs_preserves_ctx {env next : EnvState} {who : StellarAsset.Address}
    {args : List RuntimeVal} (h : requireAuthForArgs env who args = ok next) :
    next.ctx = env.ctx := by
  obtain ⟨_, _, rfl⟩ := liftHost_env_ok h; rfl

theorem requireAuth_preserves_non_nonce_slots_and_events {env next : EnvState}
    {who : StellarAsset.Address} (h : requireAuth env who = ok next) :
    next.state.events = env.state.events ∧
      ∀ slot, (∀ key, slot ≠ LedgerState.nonceSlot key) →
        next.state.store slot = env.state.store slot := by
  obtain ⟨_, hAuth, rfl⟩ := liftHost_env_ok h
  exact ⟨LedgerState.authorizeAddress_preserves_events hAuth,
    fun slot hNon => LedgerState.authorizeAddress_preserves_non_nonce_slots hAuth slot hNon⟩

theorem requireAuth_preserves_non_temp_slots {env next : EnvState}
    {who : StellarAsset.Address} (h : requireAuth env who = ok next)
    (slot : SorobanLean.Host.Storage.Slot Auth.ContractId RuntimeVal)
    (nonTemp : slot.durability ≠ .temporary) :
    next.state.store slot = env.state.store slot :=
  (requireAuth_preserves_non_nonce_slots_and_events h).2 slot fun key hEq =>
    nonTemp (hEq ▸ LedgerState.nonceSlot_durability key)

theorem requireAuth_source_wrong_account {env : EnvState} {who : SourceAccountAuth.Account}
    (noSigned : env.state.signedAuthorization = none)
    (nonempty : env.state.auth.frames ≠ [])
    (wrong : who ≠ env.state.auth.source) :
    requireAuth env (.account who) = .fail .panic := by
  simp [requireAuth, StellarAsset.Address.toStrKey,
    LedgerState.authorizeAddress_source_wrong_account env.ctx env.state who .current
      noSigned nonempty wrong,
    liftHost, Except.map]

theorem requireAuth_preserves_store_and_events {env next : EnvState}
    {who : StellarAsset.Address} (noSigned : env.state.signedAuthorization = none)
    (h : requireAuth env who = ok next) :
    next.state.store = env.state.store ∧ next.state.events = env.state.events := by
  obtain ⟨_, hAuth, rfl⟩ := liftHost_env_ok h
  exact ⟨LedgerState.authorizeAddress_source_preserves_store noSigned hAuth,
    LedgerState.authorizeAddress_preserves_events hAuth⟩

theorem requireAuthForArgs_preserves_non_nonce_slots_and_events {env next : EnvState}
    {who : StellarAsset.Address} {args : List RuntimeVal}
    (h : requireAuthForArgs env who args = ok next) :
    next.state.events = env.state.events ∧
      ∀ slot, (∀ key, slot ≠ LedgerState.nonceSlot key) →
        next.state.store slot = env.state.store slot := by
  obtain ⟨_, hAuth, rfl⟩ := liftHost_env_ok h
  exact ⟨LedgerState.authorizeAddress_preserves_events hAuth,
    fun slot hNon => LedgerState.authorizeAddress_preserves_non_nonce_slots hAuth slot hNon⟩

theorem requireAuthForArgs_preserves_store_and_events {env next : EnvState}
    {who : StellarAsset.Address} {args : List RuntimeVal}
    (noSigned : env.state.signedAuthorization = none)
    (h : requireAuthForArgs env who args = ok next) :
    next.state.store = env.state.store ∧ next.state.events = env.state.events := by
  obtain ⟨_, hAuth, rfl⟩ := liftHost_env_ok h
  exact ⟨LedgerState.authorizeAddress_source_preserves_store noSigned hAuth,
    LedgerState.authorizeAddress_preserves_events hAuth⟩

/-! ### Storage & TTL Operations (`has`, `get`, `set`, `remove`, `extend_ttl`, `extend_instance_ttl`) -/

/-- Typed storage presence check bridged to `SorobanLean.SDK.Storage.has`. -/
def storageHas {Key Value DecodeError : Type}
    (env : EnvState) (durability : Storage.Durability)
    (codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError)
    (key : Key) : Result Bool :=
  liftStorageError (Storage.has env.ctx.storage env.state.store durability codec key)

/-- Stateful typed storage write bridged to `SorobanLean.SDK.Storage.set`. -/
def storageSet {Key Value DecodeError : Type}
    (env : EnvState) (durability : Storage.Durability)
    (codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError)
    (key : Key) (value : Value) : Result EnvState :=
  liftStorageError ((Storage.set env.ctx.storage env.state.store durability codec key value).map
    fun store => { env with state := { env.state with store } })

/-- Stateful typed storage read bridged to `SorobanLean.SDK.Storage.get`. -/
def storageGet {Key Value DecodeError : Type}
    (env : EnvState) (durability : Storage.Durability)
    (codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError)
    (key : Key) : Result (Option Value) :=
  match Storage.get env.ctx.storage env.state.store durability codec key with
  | .ok val => ok val
  | .error _ => fail .panic

/-- Stateful typed storage removal bridged to `SorobanLean.SDK.Storage.remove`. -/
def storageRemove {Key Value DecodeError : Type}
    (env : EnvState) (durability : Storage.Durability)
    (codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError)
    (key : Key) : Result EnvState :=
  liftStorageError ((Storage.remove env.ctx.storage env.state.store durability codec key).map
    fun store => { env with state := { env.state with store } })

/-- Extend key TTL bridged to `SorobanLean.SDK.Storage.extendKeyTtl`. -/
def extendTtl {Key Value DecodeError : Type}
    (env : EnvState) (durability : Storage.Durability)
    (codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError)
    (key : Key) (threshold extendTo : UInt32) : Result EnvState :=
  liftStorageError ((Storage.extendKeyTtl env.ctx.storage env.state.store env.ctx.time
    durability codec key threshold extendTo).map fun store =>
      { env with state := { env.state with store } })

/-- Extend current contract instance & code TTL bridged to `LedgerState.extendInstanceTtl`. -/
def extendInstanceTtl (env : EnvState) (threshold extendTo : UInt32) : Result EnvState :=
  liftHost ((LedgerState.extendInstanceTtl env.ctx env.state env.ctx.contractId
    threshold extendTo).map fun state => { env with state })

theorem storageSet_preserves_ctx {Key Value DecodeError : Type}
    {env next : EnvState} {durability : SorobanLean.Host.Storage.Durability}
    {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError}
    {key : Key} {value : Value}
    (hSet : storageSet env durability codec key value = ok next) :
    next.ctx = env.ctx := by
  obtain ⟨_, _, rfl⟩ := liftStorageError_env_ok hSet; rfl

theorem storageRemove_preserves_ctx {Key Value DecodeError : Type}
    {env next : EnvState} {durability : SorobanLean.Host.Storage.Durability}
    {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError}
    {key : Key}
    (hRem : storageRemove env durability codec key = ok next) :
    next.ctx = env.ctx := by
  obtain ⟨_, _, rfl⟩ := liftStorageError_env_ok hRem; rfl

theorem extendTtl_preserves_ctx {Key Value DecodeError : Type}
    {env next : EnvState} {durability : SorobanLean.Host.Storage.Durability}
    {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError}
    {key : Key} {threshold extendTo : UInt32}
    (hExt : extendTtl env durability codec key threshold extendTo = ok next) :
    next.ctx = env.ctx := by
  obtain ⟨_, _, rfl⟩ := liftStorageError_env_ok hExt; rfl

theorem extendInstanceTtl_preserves_ctx {env next : EnvState} {threshold extendTo : UInt32}
    (hExt : extendInstanceTtl env threshold extendTo = ok next) :
    next.ctx = env.ctx := by
  obtain ⟨_, _, rfl⟩ := liftHost_env_ok hExt; rfl

theorem storageSet_preserves_other_slots {Key Value DecodeError : Type}
    {env next : EnvState} {durability : SorobanLean.Host.Storage.Durability}
    {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError}
    {key : Key} {value : Value}
    (hSet : storageSet env durability codec key value = ok next)
    (slot : SorobanLean.Host.Storage.Slot Auth.ContractId RuntimeVal)
    (hNe : slot ≠ env.ctx.storage.slot durability (codec.encodeKey key)) :
    next.state.store slot = env.state.store slot := by
  obtain ⟨store, hs, rfl⟩ := liftStorageError_env_ok hSet
  exact (SorobanLean.Host.Storage.put_contract_data_effect _ _ _ _ _ _ hs).2.2 slot hNe

theorem storageRemove_preserves_other_slots {Key Value DecodeError : Type}
    {env next : EnvState} {durability : SorobanLean.Host.Storage.Durability}
    {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError}
    {key : Key}
    (hRem : storageRemove env durability codec key = ok next)
    (slot : SorobanLean.Host.Storage.Slot Auth.ContractId RuntimeVal)
    (hNe : slot ≠ env.ctx.storage.slot durability (codec.encodeKey key)) :
    next.state.store slot = env.state.store slot := by
  obtain ⟨store, hr, rfl⟩ := liftStorageError_env_ok hRem
  exact (SorobanLean.Host.Storage.del_contract_data_effect _ _ _ _ _ hr).2 slot hNe

theorem storageRemove_clears_slot {Key Value DecodeError : Type}
    {env next : EnvState} {durability : SorobanLean.Host.Storage.Durability}
    {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError}
    {key : Key}
    (hRem : storageRemove env durability codec key = ok next) :
    next.state.store (env.ctx.storage.slot durability (codec.encodeKey key)) = none := by
  obtain ⟨store, hr, rfl⟩ := liftStorageError_env_ok hRem
  exact (SorobanLean.Host.Storage.del_contract_data_effect _ _ _ _ _ hr).1

theorem storageGet_congr_slot {Key Value DecodeError : Type}
    {env1 env2 : EnvState} {durability : SorobanLean.Host.Storage.Durability}
    {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError}
    {key : Key}
    (hCtx : env2.ctx.storage = env1.ctx.storage)
    (hSlot : env2.state.store (env1.ctx.storage.slot durability (codec.encodeKey key)) =
      env1.state.store (env1.ctx.storage.slot durability (codec.encodeKey key))) :
    storageGet env2 durability codec key = storageGet env1 durability codec key := by
  simp only [storageGet, Storage.get, Storage.has,
    SorobanLean.Host.Storage.has_contract_data_spec,
    SorobanLean.Host.Storage.get_contract_data_spec,
    SorobanLean.Host.Storage.valueAt, hCtx, hSlot]

theorem storageGet_after_set {Key Value DecodeError : Type}
    {env next : EnvState} {durability : Storage.Durability}
    {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError}
    {key : Key} {value : Value}
    (hSet : storageSet env durability codec key value = ok next)
    (hCodec : codec.decodeValue (codec.encodeValue value) = .ok value) :
    storageGet next durability codec key = ok (some value) := by
  obtain ⟨store, hs, rfl⟩ := liftStorageError_env_ok hSet
  simp [storageGet,
    Storage.get_after_set env.ctx.storage env.state.store store durability codec key value hs hCodec]

theorem storageGet_after_remove {Key Value DecodeError : Type}
    {env next : EnvState} {durability : Storage.Durability}
    {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError}
    {key : Key}
    (hRem : storageRemove env durability codec key = ok next) :
    storageGet next durability codec key = ok none := by
  obtain ⟨store, hr, rfl⟩ := liftStorageError_env_ok hRem
  simp [storageGet,
    Storage.get_after_remove env.ctx.storage env.state.store store durability codec key hr]

theorem storageHas_after_set {Key Value DecodeError : Type}
    {env next : EnvState} {durability : Storage.Durability}
    {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError}
    {key : Key} {value : Value}
    (hSet : storageSet env durability codec key value = ok next) :
    storageHas next durability codec key = ok true := by
  obtain ⟨store, hs, rfl⟩ := liftStorageError_env_ok hSet
  have hWrite := SorobanLean.Host.Storage.write_access_of_put_contract_data_ok
    env.ctx.storage env.state.store store durability (codec.encodeKey key) (codec.encodeValue value) hs
  have hRead := SorobanLean.Host.Storage.enforce_read_of_write env.ctx.storage _ hWrite
  have hVal := (SorobanLean.Host.Storage.put_contract_data_effect
    env.ctx.storage env.state.store store durability (codec.encodeKey key) (codec.encodeValue value) hs).1
  refine liftStorageError_ok_iff.mpr ?_
  simp only [Storage.has, SorobanLean.Host.Storage.has_contract_data_spec, hRead, Except.map]
  cases hSlot : store (env.ctx.storage.slot durability (codec.encodeKey key)) with
  | none => simp [SorobanLean.Host.Storage.valueAt, hSlot] at hVal
  | some _ => simp [SorobanLean.Host.Storage.valueAt, hSlot]

theorem storageHas_after_remove {Key Value DecodeError : Type}
    {env next : EnvState} {durability : SorobanLean.Host.Storage.Durability}
    {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError}
    {key : Key}
    (hRem : storageRemove env durability codec key = ok next) :
    storageHas next durability codec key = ok false := by
  obtain ⟨store, hr, rfl⟩ := liftStorageError_env_ok hRem
  have hWrite := SorobanLean.Host.Storage.write_access_of_del_contract_data_ok
    env.ctx.storage env.state.store store durability (codec.encodeKey key) hr
  have hRead := SorobanLean.Host.Storage.enforce_read_of_write env.ctx.storage _ hWrite
  have hEntry := (SorobanLean.Host.Storage.del_contract_data_effect
    env.ctx.storage env.state.store store durability (codec.encodeKey key) hr).1
  refine liftStorageError_ok_iff.mpr ?_
  simp [Storage.has, SorobanLean.Host.Storage.has_contract_data_spec, hRead, Except.map,
    SorobanLean.Host.Storage.valueAt, hEntry]

theorem extendTtl_preserves_values {Key Value DecodeError : Type}
    {env next : EnvState} {durability : SorobanLean.Host.Storage.Durability}
    {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError}
    {key : Key} {threshold extendTo : UInt32}
    (hExt : extendTtl env durability codec key threshold extendTo = ok next)
    (slot : SorobanLean.Host.Storage.Slot Auth.ContractId RuntimeVal) :
    SorobanLean.Host.Storage.valueAt next.state.store slot =
      SorobanLean.Host.Storage.valueAt env.state.store slot := by
  obtain ⟨store, hRes, rfl⟩ := liftStorageError_env_ok hExt
  exact SorobanLean.Host.Storage.extend_contract_data_ttl_preserves_value
    env.ctx.storage env.state.store store env.ctx.time durability (codec.encodeKey key)
    threshold extendTo hRes slot

theorem extendInstanceTtl_preserves_auth_and_events {env next : EnvState}
    {threshold extendTo : UInt32}
    (hExt : extendInstanceTtl env threshold extendTo = ok next) :
    next.state.auth = env.state.auth ∧
      next.state.signedAuthorization = env.state.signedAuthorization ∧
      next.state.events = env.state.events := by
  have hMap := liftHost_ok_iff.mp hExt
  cases hRes : LedgerState.extendInstanceTtl env.ctx env.state env.ctx.contractId threshold extendTo with
  | error => simp [hRes, Except.map] at hMap
  | ok st =>
    simp [hRes, Except.map] at hMap
    subst next
    unfold LedgerState.extendInstanceTtl at hRes
    cases hTtl : ContractTtl.extendBoth env.ctx.ttlContext
        (LedgerState.effectiveReferences env.state.store env.state.contractTtl)
        env.ctx.time env.ctx.contractId threshold extendTo with
    | error => simp [hTtl, Except.mapError, Bind.bind, Except.bind] at hRes
    | ok ttl =>
      simp [hTtl, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure] at hRes
      subst st
      exact ⟨rfl, rfl, rfl⟩

/-! ### Events -/

/-- Stateful event publication bridged to `SorobanLean.SDK.Events.publish`. -/
def emitEvent (env : EnvState) (topics : List RuntimeVal) (data : RuntimeVal) : Result EnvState :=
  let events := Events.publish env.state.events env.ctx.contractId topics data
  ok { env with state := { env.state with events } }

theorem emitEvent_preserves_ctx_and_store {env next : EnvState}
    {topics : List RuntimeVal} {data : RuntimeVal}
    (hEmit : emitEvent env topics data = ok next) :
    next.ctx = env.ctx ∧ next.state.store = env.state.store := by
  unfold emitEvent at hEmit
  simp only [ok.injEq] at hEmit
  subst hEmit
  exact ⟨rfl, rfl⟩

theorem emitEvent_preserves_ctx {env next : EnvState}
    {topics : List RuntimeVal} {data : RuntimeVal}
    (hEmit : emitEvent env topics data = ok next) :
    next.ctx = env.ctx :=
  (emitEvent_preserves_ctx_and_store hEmit).1

theorem storageGet_after_emitEvent {Key Value DecodeError : Type}
    {env next : EnvState} {durability : SorobanLean.Host.Storage.Durability}
    {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError}
    {key : Key} {topics : List RuntimeVal} {data : RuntimeVal}
    (hEmit : emitEvent env topics data = ok next) :
    storageGet next durability codec key = storageGet env durability codec key := by
  obtain ⟨hCtx, hStore⟩ := emitEvent_preserves_ctx_and_store hEmit
  exact storageGet_congr_slot (congrArg LedgerState.Context.storage hCtx) (congrFun hStore _)

theorem emitEvent_appends (env : EnvState) (topics : List RuntimeVal) (data : RuntimeVal) :
    ∃ next, emitEvent env topics data = ok next ∧
      next.state.events.toList = env.state.events.toList ++
        [⟨env.ctx.contractId, topics, data, false, true⟩] := by
  refine ⟨_, rfl, Events.publish_spec _ _ _ _⟩

/-! ### Ledger Context Getters (`sequence`, `timestamp`, `current_contract_address`) -/

def ledgerSequence (env : EnvState) : Result Std.U32 :=
  match Ledger.sequence env.ctx.ledgerInfo with
  | .ok seq => ok ⟨seq.toBitVec⟩
  | .error _ => fail .panic

def ledgerTimestamp (env : EnvState) : Result Std.U64 :=
  match Ledger.timestamp env.ctx.ledgerInfo with
  | .ok ts => ok ⟨ts.toBitVec⟩
  | .error _ => fail .panic

def currentContractAddress (env : EnvState) : Result StellarAsset.Address :=
  match Env.current_contract_address (some env.ctx.contractId) with
  | .ok addr => ok (.contract addr.contractId)
  | .error _ => fail .panic

theorem ledgerSequence_spec {env : EnvState} {info : Ledger.Info}
    (hInfo : env.ctx.ledgerInfo = some info) :
    ∃ s, ledgerSequence env = ok s ∧ s.val = info.sequence.toNat := by
  refine ⟨⟨info.sequence⟩, ?_, rfl⟩
  simp [ledgerSequence, Ledger.sequence, LedgerContext.getLedgerSequence, hInfo, Except.map]

theorem ledgerTimestamp_spec {env : EnvState} {info : Ledger.Info}
    (hInfo : env.ctx.ledgerInfo = some info) :
    ∃ t, ledgerTimestamp env = ok t ∧ t.val = info.timestamp.toNat := by
  refine ⟨⟨info.timestamp⟩, ?_, rfl⟩
  simp [ledgerTimestamp, Ledger.timestamp, LedgerContext.getLedgerTimestamp, hInfo, Except.map]

theorem currentContractAddress_spec (env : EnvState) :
    currentContractAddress env = ok (.contract env.ctx.contractId) := rfl

/-! ### SAC / Token Operations -/

/-- Stateful SAC balance query bridged to `SorobanLean.Host.StellarAsset.balance`.
**Precondition (BUG-2.1):** `StellarAsset.balance` extends the token contract's instance and
code TTLs (`6 * 17280`, `7 * 17280`) before reading the balance, so `env.ctx.ttlContext` must
permit `.readWrite` access to those TTL slots (and returns the updated `EnvState`). -/
def tokenBalance (env : EnvState) (account : StellarAsset.Address) : Result (Int × EnvState) :=
  liftHost ((StellarAsset.balance env.ctx env.state account).map fun (val, state) =>
    (val, { env with state }))

/-- Stateful SAC allowance query bridged to `SorobanLean.Host.StellarAsset.allowance`.
Extends the token contract's instance and code TTLs per SAC entry-point semantics. -/
def tokenAllowance (env : EnvState) (owner spender : StellarAsset.Address) :
    Result (Int × EnvState) :=
  liftHost ((StellarAsset.allowance env.ctx env.state owner spender).map fun (val, state) =>
    (val, { env with state }))

/-- Stateful SAC token transfer bridged to `SorobanLean.Host.StellarAsset.transfer`. -/
def sacTransfer (env : EnvState) (sender destination : StellarAsset.Address) (amount : Int) :
    Result EnvState :=
  liftHost ((StellarAsset.transfer env.ctx env.state sender destination none amount).map
    fun state => { env with state })

/-- Stateful SAC token transfer supporting `MuxedAddress` recipients (`token::Client::transfer`). -/
def sacTransferMuxed (env : EnvState) (sender : StellarAsset.Address)
    (destination : MuxedAddress) (amount : Int) : Result EnvState :=
  liftHost ((StellarAsset.transfer env.ctx env.state sender destination.address
    (destination.id.map UInt64.toBitVec) amount).map fun state => { env with state })

/-- Recoverable `try_transfer` bridged to `StellarAsset.transfer` via `liftHostRecoverable`,
preserving `ContractError` / `InvokeError` codes and rolling back `EnvState` on failure. -/
def trySacTransfer (env : EnvState) (sender : StellarAsset.Address)
    (destination : MuxedAddress) (amount : Int) :
    Result (Except InvokeError Unit × EnvState) :=
  match StellarAsset.transfer env.ctx env.state sender destination.address
      (destination.id.map UInt64.toBitVec) amount with
  | .ok state => ok (.ok (), { env with state })
  | .error err =>
    match HostError.recoveryCode err with
    | some _ => ok (.error (InvokeError.ofHostError err), env)
    | none => fail .panic

/-- Stateful SAC `transfer_from` bridged to `SorobanLean.Host.StellarAsset.transferFrom`. -/
def tokenTransferFrom (env : EnvState) (spender owner destination : StellarAsset.Address)
    (amount : Int) : Result EnvState :=
  liftHost ((StellarAsset.transferFrom env.ctx env.state spender owner destination amount).map
    fun state => { env with state })

/-- Stateful SAC `mint` bridged to `SorobanLean.Host.StellarAsset.mint`. -/
def tokenMint (env : EnvState) (destination : StellarAsset.Address) (amount : Int) :
    Result EnvState :=
  liftHost ((StellarAsset.mint env.ctx env.state destination amount).map
    fun state => { env with state })

/-- Stateful SAC `burn` bridged to `SorobanLean.Host.StellarAsset.burn`. -/
def tokenBurn (env : EnvState) (owner : StellarAsset.Address) (amount : Int) :
    Result EnvState :=
  liftHost ((StellarAsset.burn env.ctx env.state owner none amount).map
    fun state => { env with state })

theorem tokenBalance_preserves_ctx {env next : EnvState} {account : StellarAsset.Address}
    {val : Int} (hBal : tokenBalance env account = ok (val, next)) :
    next.ctx = env.ctx := by
  obtain ⟨_, _, rfl⟩ := liftHost_val_env_ok hBal; rfl

theorem tokenAllowance_preserves_ctx {env next : EnvState}
    {owner spender : StellarAsset.Address} {val : Int}
    (hAllow : tokenAllowance env owner spender = ok (val, next)) :
    next.ctx = env.ctx := by
  obtain ⟨_, _, rfl⟩ := liftHost_val_env_ok hAllow; rfl

theorem sacTransfer_elim {env next : EnvState}
    {sender destination : StellarAsset.Address} {amount : Int}
    (h : sacTransfer env sender destination amount = ok next) :
    ∃ st, StellarAsset.transfer env.ctx env.state sender destination none amount = .ok st ∧
      next = { env with state := st } :=
  liftHost_env_ok h

theorem sacTransfer_preserves_ctx {env next : EnvState}
    {sender destination : StellarAsset.Address} {amount : Int}
    (h : sacTransfer env sender destination amount = ok next) :
    next.ctx = env.ctx := by
  obtain ⟨_, _, rfl⟩ := sacTransfer_elim h; rfl

theorem sacTransferMuxed_preserves_ctx {env next : EnvState}
    {sender : StellarAsset.Address} {destination : MuxedAddress} {amount : Int}
    (h : sacTransferMuxed env sender destination amount = ok next) :
    next.ctx = env.ctx := by
  obtain ⟨_, _, rfl⟩ := liftHost_env_ok h; rfl

theorem trySacTransfer_preserves_ctx {env next : EnvState}
    {sender : StellarAsset.Address} {destination : MuxedAddress} {amount : Int}
    {res : Except InvokeError Unit}
    (h : trySacTransfer env sender destination amount = ok (res, next)) :
    next.ctx = env.ctx := by
  unfold trySacTransfer at h
  cases hTr : StellarAsset.transfer env.ctx env.state sender destination.address
      (destination.id.map UInt64.toBitVec) amount with
  | ok st =>
    simp only [hTr, ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩; rfl
  | error err =>
    simp only [hTr] at h
    cases hRec : HostError.recoveryCode err with
    | none => simp [hRec, Result.fail_eq_vis] at h
    | some _ =>
      simp only [hRec, ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩; rfl

theorem tokenTransferFrom_elim {env next : EnvState}
    {spender owner destination : StellarAsset.Address} {amount : Int}
    (h : tokenTransferFrom env spender owner destination amount = ok next) :
    ∃ st, StellarAsset.transferFrom env.ctx env.state spender owner destination amount = .ok st ∧
      next = { env with state := st } :=
  liftHost_env_ok h

theorem tokenTransferFrom_preserves_ctx {env next : EnvState}
    {spender owner destination : StellarAsset.Address} {amount : Int}
    (h : tokenTransferFrom env spender owner destination amount = ok next) :
    next.ctx = env.ctx := by
  obtain ⟨_, _, rfl⟩ := tokenTransferFrom_elim h; rfl

theorem tokenMint_preserves_ctx {env next : EnvState}
    {destination : StellarAsset.Address} {amount : Int}
    (h : tokenMint env destination amount = ok next) :
    next.ctx = env.ctx := by
  obtain ⟨_, _, rfl⟩ := liftHost_env_ok h; rfl

theorem tokenBurn_preserves_ctx {env next : EnvState}
    {owner : StellarAsset.Address} {amount : Int}
    (h : tokenBurn env owner amount = ok next) :
    next.ctx = env.ctx := by
  obtain ⟨_, _, rfl⟩ := liftHost_env_ok h; rfl

theorem tokenBalance_extends_ttl {env next : EnvState} {account : StellarAsset.Address}
    {val : Int} (hBal : tokenBalance env account = ok (val, next)) :
    ∃ live, StellarAsset.extend env.ctx env.state = .ok live ∧
      next.state.contractTtl = live.contractTtl := by
  obtain ⟨_, hb, rfl⟩ := liftHost_val_env_ok hBal
  obtain ⟨live, hExt, _, hTtl⟩ := StellarAsset.balance_extends_ttl hb
  exact ⟨live, hExt, hTtl⟩

theorem tokenBalance_matches_invoke {env next : EnvState} {account : StellarAsset.Address}
    {val : Int} (hBal : tokenBalance env account = ok (val, next)) :
    StellarAsset.invoke env.ctx env.state "balance" [account.value] =
      .ok (StellarAsset.intValue val, next.state) := by
  obtain ⟨_, hb, rfl⟩ := liftHost_val_env_ok hBal
  rw [StellarAsset.invoke_balance_eq_balance, hb]; rfl

theorem tokenBalance_preserves_other_slots {env next : EnvState} {account : StellarAsset.Address}
    {val : Int} (hBal : tokenBalance env account = ok (val, next))
    (slot : SorobanLean.Host.Storage.Slot Auth.ContractId RuntimeVal)
    (outside : ∀ owner, slot ≠ env.ctx.storage.slot .persistent (SacContractBalance.key owner)) :
    next.state.store slot = env.state.store slot :=
  StellarAsset.balance_call_preserves_other_slots account (tokenBalance_matches_invoke hBal) slot outside

theorem tokenAllowance_preserves_store {env next : EnvState}
    {owner spender : StellarAsset.Address} {val : Int}
    (hAllow : tokenAllowance env owner spender = ok (val, next)) :
    next.state.store = env.state.store := by
  obtain ⟨_, ha, rfl⟩ := liftHost_val_env_ok hAllow
  unfold StellarAsset.allowance at ha
  cases he : StellarAsset.extend env.ctx env.state with
  | error => simp [he, Bind.bind, Except.bind] at ha
  | ok live =>
    simp only [he, Bind.bind, Except.bind] at ha
    cases hr : SacAllowance.read env.ctx.storage env.ctx.time live.store owner.value spender.value with
    | error => simp [hr] at ha
    | ok q =>
      simp only [hr, Pure.pure, Except.pure, Except.ok.injEq] at ha
      obtain ⟨_, rfl⟩ := ha
      simp only [StellarAsset.extend, Except.mapError, Bind.bind, Except.bind, Pure.pure,
        Except.pure] at he
      split at he <;> cases he; rfl

theorem sacTransfer_preserves_non_nonce_slots {env next : EnvState}
    {sender destination : StellarAsset.Address} {amount : Int}
    (okTransfer : sacTransfer env sender destination amount = ok next)
    (slot : Storage.Slot Auth.ContractId RuntimeVal)
    (outside : ∀ owner, slot ≠ env.ctx.storage.slot .persistent (SacContractBalance.key owner))
    (nonNonce : ∀ key, slot ≠ LedgerState.nonceSlot key) :
    next.state.store slot = env.state.store slot := by
  obtain ⟨_, ht, rfl⟩ := liftHost_env_ok okTransfer
  exact StellarAsset.transfer_preserves_non_nonce_slots ht slot outside nonNonce

theorem sacTransfer_preserves_persistent_other_slots {env next : EnvState}
    {sender destination : StellarAsset.Address} {amount : Int}
    (okTransfer : sacTransfer env sender destination amount = ok next)
    (slot : Storage.Slot Auth.ContractId RuntimeVal)
    (nonTemp : slot.durability ≠ .temporary)
    (outside : ∀ owner, slot ≠ env.ctx.storage.slot .persistent (SacContractBalance.key owner)) :
    next.state.store slot = env.state.store slot := by
  obtain ⟨_, ht, rfl⟩ := liftHost_env_ok okTransfer
  exact StellarAsset.transfer_preserves_persistent_other_slots ht slot nonTemp outside

theorem sacTransfer_preserves_other_slots {env next : EnvState}
    {sender destination : StellarAsset.Address} {amount : Int}
    (noSigned : env.state.signedAuthorization = none)
    (okTransfer : sacTransfer env sender destination amount = ok next)
    (slot : Storage.Slot Auth.ContractId RuntimeVal)
    (outside : ∀ owner, slot ≠ env.ctx.storage.slot .persistent (SacContractBalance.key owner)) :
    next.state.store slot = env.state.store slot := by
  obtain ⟨_, ht, rfl⟩ := liftHost_env_ok okTransfer
  exact StellarAsset.transfer_preserves_other_slots noSigned ht slot outside

theorem trySacTransfer_contractError_preserves_state {env : EnvState}
    {sender : StellarAsset.Address} {destination : MuxedAddress} {amount : Int} {code : UInt32}
    (hErr : StellarAsset.transfer env.ctx env.state sender destination.address
      (destination.id.map UInt64.toBitVec) amount = .error (.contractError code)) :
    trySacTransfer env sender destination amount = ok (.error (.contract code), env) := by
  simp [trySacTransfer, hErr, HostError.recoveryCode, InvokeError.ofHostError]

/-! ### Cross-Contract Invocation (`invoke_contract` / `try_invoke_contract`) -/

def invokeContract (env : EnvState) (calleeId : Auth.ContractId) (func : String)
    (args : List RuntimeVal)
    (body : ExceptT HostError (StateM LedgerState.State) RuntimeVal) :
    Result (RuntimeVal × EnvState) :=
  let (res, nextState) := LedgerState.call .prohibited calleeId func args body env.state
  liftHost (res.map (·, { env with state := nextState }))

def tryInvokeContract (env : EnvState) (calleeId : Auth.ContractId) (func : String)
    (args : List RuntimeVal)
    (body : ExceptT HostError (StateM LedgerState.State) RuntimeVal) :
    Result (Except InvokeError RuntimeVal × EnvState) :=
  match LedgerState.call .prohibited calleeId func args body env.state with
  | (.ok val, nextState) => ok (.ok val, { env with state := nextState })
  | (.error err, rolledBack) =>
    match HostError.recoveryCode err with
    | some _ => ok (.error (InvokeError.ofHostError err), { env with state := rolledBack })
    | none => fail .panic

theorem invokeContract_elim {env next : EnvState} {calleeId : Auth.ContractId}
    {func : String} {args : List RuntimeVal}
    {body : ExceptT HostError (StateM LedgerState.State) RuntimeVal} {ret : RuntimeVal}
    (h : invokeContract env calleeId func args body = ok (ret, next)) :
    ∃ childState,
      LedgerState.checkReentry .prohibited env.state.activeFrames calleeId = .ok () ∧
      body.run (LedgerState.pushAuthFrame ⟨calleeId, func, args⟩ env.state) = (.ok ret, childState) ∧
      next = { env with state := LedgerState.popAuthFrame childState } := by
  unfold invokeContract liftHost at h
  dsimp only at h
  unfold LedgerState.call at h
  cases hRe : LedgerState.checkReentry .prohibited env.state.activeFrames calleeId with
  | error => simp [hRe, Except.map, Result.fail_eq_vis] at h
  | ok u =>
    cases u
    simp only [hRe] at h
    cases hRun : body.run (LedgerState.pushAuthFrame ⟨calleeId, func, args⟩ env.state) with
    | mk res childState =>
      rw [hRun] at h
      cases res with
      | error => simp [Except.map, Result.fail_eq_vis] at h
      | ok v =>
        simp [Except.map] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨childState, rfl, rfl, rfl⟩

theorem invokeContract_preserves_ctx {env next : EnvState} {calleeId : Auth.ContractId}
    {func : String} {args : List RuntimeVal}
    {body : ExceptT HostError (StateM LedgerState.State) RuntimeVal} {ret : RuntimeVal}
    (h : invokeContract env calleeId func args body = ok (ret, next)) :
    next.ctx = env.ctx := by
  obtain ⟨_, _, _, rfl⟩ := invokeContract_elim h; rfl

theorem tryInvokeContract_preserves_ctx {env next : EnvState} {calleeId : Auth.ContractId}
    {func : String} {args : List RuntimeVal}
    {body : ExceptT HostError (StateM LedgerState.State) RuntimeVal}
    {res : Except InvokeError RuntimeVal}
    (h : tryInvokeContract env calleeId func args body = ok (res, next)) :
    next.ctx = env.ctx := by
  unfold tryInvokeContract at h
  cases hCall : LedgerState.call .prohibited calleeId func args body env.state with
  | mk out st =>
    cases out with
    | ok val =>
      simp only [hCall, ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩; rfl
    | error err =>
      simp only [hCall] at h
      cases hRec : HostError.recoveryCode err with
      | none => simp [hRec, Result.fail_eq_vis] at h
      | some _ =>
        simp only [hRec, ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩; rfl

theorem invokeContract_reentry_prohibited_fails (env : EnvState)
    (calleeId : Auth.ContractId) (func : String) (args : List RuntimeVal)
    (body : ExceptT HostError (StateM LedgerState.State) RuntimeVal)
    (reentrant : (LedgerState.reentryDistance env.state.activeFrames calleeId).isSome) :
    invokeContract env calleeId func args body = .fail .panic := by
  unfold invokeContract
  cases hDist : LedgerState.reentryDistance env.state.activeFrames calleeId with
  | none => simp [hDist] at reentrant
  | some idx =>
    simp [LedgerState.call, LedgerState.checkReentry, hDist, liftHost, Except.map]

theorem tryInvokeContract_recovers_contractError (env : EnvState)
    (calleeId : Auth.ContractId) (func : String) (args : List RuntimeVal)
    (body : ExceptT HostError (StateM LedgerState.State) RuntimeVal)
    (code : UInt32) (rolledBack : LedgerState.State)
    (hCall : LedgerState.call .prohibited calleeId func args body env.state =
      (.error (.contractError code), rolledBack)) :
    tryInvokeContract env calleeId func args body =
      ok (.error (.contract code), { env with state := rolledBack }) := by
  simp [tryInvokeContract, hCall, HostError.recoveryCode, InvokeError.ofHostError]

theorem tryInvokeContract_nonRecoverable_panics (env : EnvState)
    (calleeId : Auth.ContractId) (func : String) (args : List RuntimeVal)
    (body : ExceptT HostError (StateM LedgerState.State) RuntimeVal)
    (err : HostError) (rolledBack : LedgerState.State)
    (hNon : HostError.recoveryCode err = none)
    (hCall : LedgerState.call .prohibited calleeId func args body env.state =
      (.error err, rolledBack)) :
    tryInvokeContract env calleeId func args body = .fail .panic := by
  simp [tryInvokeContract, hCall, hNon]

/-! ### Atomic Execution Wrapper -/

/-- Execute an Aeneas-extracted entrypoint atomically against `LedgerState.State`:
any Aeneas `fail` (`panic_with_error!` / overflow / auth error) rolls back the
entire `EnvState` cleanly. -/
def runAtomic (fn : EnvState → α → Result (β × EnvState)) (env : EnvState) (arg : α) :
    Result β × EnvState :=
  match Result.match (fn env arg) with
  | .ok (res, next) => (.ok res, next)
  | .vis (.fail e) _ => (.fail e, env)
  | .div => (.div, env)

theorem runAtomic_fail_rolls_back {fn : EnvState → α → Result (β × EnvState)}
    {env : EnvState} {arg : α} {e : Error}
    (failed : fn env arg = .fail e) :
    runAtomic fn env arg = (.fail e, env) := by
  simp [runAtomic, failed, Result.match.fail]

theorem runAtomic_ok {fn : EnvState → α → Result (β × EnvState)}
    {env next : EnvState} {arg : α} {res : β}
    (succeeded : fn env arg = .ok (res, next)) :
    runAtomic fn env arg = (.ok res, next) := by
  simp [runAtomic, succeeded, Result.match.ok]

theorem runAtomic_unauthorized_rolls_back {α β : Type _}
    (caller : SourceAccountAuth.Account) (env : EnvState) (arg : α)
    (body : α → EnvState → Result (β × EnvState))
    (noSigned : env.state.signedAuthorization = none)
    (nonempty : env.state.auth.frames ≠ [])
    (wrong : caller ≠ env.state.auth.source) :
    runAtomic
      (fun e a => do
        let e1 ← requireAuth e (.account caller)
        body a e1)
      env arg = (.fail .panic, env) := by
  apply runAtomic_fail_rolls_back
  simp [requireAuth_source_wrong_account noSigned nonempty wrong]

end SorobanLeanAeneas.HostBridge
