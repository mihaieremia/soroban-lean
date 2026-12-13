import SorobanLean.Host.StrKey
import SorobanLean.ProofAudit

/-!
Address-keyed transfers over live persistent u64 balances. Missing balances
read as zero and a successful transfer writes both keys, even for zero.
The caller supplies the sender's authorization outcome and whether the nested
call returned normally with unit. Only the local balance projection is
modeled. The hook cannot write this contract's balances. Key serialization,
footprints, restoration, TTL, metering and callback execution are external.
-/
namespace SorobanLean.Host.Transfer

open StrKey

abbrev Balances := Address → Option UInt64

def balance (s : Balances) (a : Address) := (s a).getD 0

inductive Error where
  | denied | sameAccount | insufficient | overflow | hookFailed
  deriving DecidableEq, Repr

/-- Precompute both checked amounts before writing either balance. -/
def next (s : Balances) (a b : Address) (n : UInt64) : Except Error (UInt64 × UInt64) :=
  if a = b then .error .sameAccount
  else if (balance s a).toNat < n.toNat then .error .insufficient
  else if (balance s b).toNat + n.toNat < 2^64 then
    .ok (UInt64.ofNat ((balance s a).toNat - n.toNat),
         UInt64.ofNat ((balance s b).toNat + n.toNat))
  else .error .overflow

def writePair (s : Balances) (a b : Address) (x y : UInt64) : Balances :=
  fun key => if key = b then some y else if key = a then some x else s key

/-- Run the post-write hook against the tentative balance projection. -/
def execute (s : Balances) (a b : Address) (n : UInt64) (authorized : Bool)
    (hook : Balances → Bool) : Except Error Balances :=
  if authorized then
    match next s a b n with
    | .error e => .error e
    | .ok (x, y) =>
      let staged := writePair s a b x y
      if hook staged then .ok staged else .error .hookFailed
  else .error .denied

def transfer (s : Balances) (a b : Address) (n : UInt64) (authorized nestedOk : Bool) :=
  execute s a b n authorized (fun _ => nestedOk)

def commit (s : Balances) (result : Except Error Balances) : Balances :=
  match result with
  | .ok staged => staged
  | .error _ => s

variable {s t : Balances} {a b k : Address} {n x y : UInt64}
  {auth : Bool} {hook : Balances → Bool} {e : Error}

/-- The checked arithmetic matches the mathematical debit and credit exactly. -/
theorem next_ok_iff :
    next s a b n = .ok (x, y) ↔
      a ≠ b ∧ x.toNat + n.toNat = (balance s a).toNat ∧
        y.toNat = (balance s b).toNat + n.toNat := by
  constructor
  · intro h
    unfold next at h
    split at h
    · contradiction
    rename_i distinct
    split at h
    · contradiction
    rename_i funds
    split at h
    · rename_i fits
      cases h
      rw [UInt64.toNat_ofNat_of_lt' fits,
        UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.sub_le ..) (balance s a).toNat_lt)]
      exact ⟨distinct, Nat.sub_add_cancel (Nat.le_of_not_gt funds), rfl⟩
    · contradiction
  · rintro ⟨distinct, debit, credit⟩
    have funds : ¬ (balance s a).toNat < n.toNat := by omega
    have fits : (balance s b).toNat + n.toNat < 2^64 := credit ▸ y.toNat_lt
    rw [next, ite_eq_right distinct, ite_eq_right funds, ite_eq_left fits]
    have left : (balance s a).toNat - n.toNat = x.toNat := by omega
    rw [left, ← credit, UInt64.ofNat_toNat, UInt64.ofNat_toNat]

/-- Every success has an authorized sender and an accepting hook on the staged state. -/
theorem execute_ok_iff :
    execute s a b n auth hook = .ok t ↔
      auth = true ∧ hook t = true ∧ ∃ x y, next s a b n = .ok (x, y) ∧ t = writePair s a b x y := by
  cases auth <;> cases hn : next s a b n with
  | error e => simp [execute, hn]
  | ok pair =>
    rcases pair with ⟨x, y⟩
    by_cases h : hook (writePair s a b x y) = true
    all_goals simp [execute, hn, h] <;> grind

theorem changes (ok : execute s a b n auth hook = .ok t) :
    (balance t a).toNat + n.toNat = (balance s a).toNat ∧
      (balance t b).toNat = (balance s b).toNat + n.toNat := by
  obtain ⟨_, _, x, y, pre, rfl⟩ := execute_ok_iff.mp ok
  obtain ⟨distinct, debit, credit⟩ := next_ok_iff.mp pre
  simpa [balance, writePair, distinct] using And.intro debit credit

theorem conservation (ok : execute s a b n auth hook = .ok t) :
    (balance t a).toNat + (balance t b).toNat =
      (balance s a).toNat + (balance s b).toNat := by
  obtain ⟨_, _⟩ := changes ok
  omega

/-- Equality of options also preserves the absence of an unrelated key. -/
theorem frame (ok : execute s a b n auth hook = .ok t) (ka : k ≠ a) (kb : k ≠ b) :
    t k = s k := by
  obtain ⟨_, _, x, y, _, rfl⟩ := execute_ok_iff.mp ok
  simp [writePair, ka, kb]

theorem rollback (failed : execute s a b n auth hook = .error e) :
    commit s (execute s a b n auth hook) = s := by rw [failed]; rfl

theorem unauthorized (s : Balances) (a b : Address) (n : UInt64) (hook : Balances → Bool) :
    execute s a b n false hook = .error .denied := rfl

theorem rejected_hook (pre : next s a b n = .ok (x, y))
    (rejected : hook (writePair s a b x y) = false) :
    execute s a b n true hook = .error .hookFailed ∧
      commit s (execute s a b n true hook) = s := by
  simp [execute, pre, rejected, commit]

/-- Count only the supplied finite set of keys. Duplicate entries count repeatedly. -/
def total (s : Balances) (keys : List Address) :=
  (keys.map fun key => (balance s key).toNat).sum

theorem total_delta (ok : execute s a b n auth hook = .ok t) (keys : List Address) :
    total t keys + keys.count a * n.toNat = total s keys + keys.count b * n.toNat := by
  obtain ⟨debit, credit⟩ := changes ok
  obtain ⟨_, _, _, _, pre, _⟩ := execute_ok_iff.mp ok
  have dis := (next_ok_iff.mp pre).1
  induction keys with
  | nil => simp [total]
  | cons k ks ih =>
    simp only [total, List.map_cons, List.sum_cons, List.count_cons] at *
    by_cases ka : k = a
    · subst k
      simp [dis, Nat.add_mul]
      omega
    by_cases kb : k = b
    · subst k
      simp [ka, Nat.add_mul]
      omega
    have same : balance t k = balance s k := by simp [balance, frame ok ka kb]
    simp [ka, kb, same]
    omega

/-- All committed executions preserve totals over lists containing both keys equally often. -/
theorem total_conservation (s : Balances) (a b : Address) (n : UInt64) (auth : Bool)
    (hook : Balances → Bool) (keys : List Address) (paired : keys.count a = keys.count b) :
    total (commit s (execute s a b n auth hook)) keys = total s keys := by
  cases h : execute s a b n auth hook with
  | error _ => rfl
  | ok t =>
    have delta := total_delta h keys
    rw [paired] at delta
    exact Nat.add_right_cancel delta

/-!
Stateful interpretation of one transfer shape emitted by the pinned Aeneas.
Dictionary arguments identify the supported Address and u64 codecs in that
shape. Bodies below assume those codecs faithfully round-trip live entries.
Use a failing computation to represent a failed frame and discard all writes.
-/
namespace Interpretation

structure Context where
  authorized : Address → Bool
  invoke : Address → String → Balances → Bool

def Result (α : Type) := Context → Balances → Except Error (α × Balances)

def ret (v : α) : Result α := fun _ s => .ok (v, s)

def seqBind (f : Result α) (g : α → Result β) : Result β := fun ctx s =>
  match f ctx s with
  | .error e => .error e
  | .ok (x, t) => g x ctx t

instance : Monad Result where
  pure := ret
  bind := seqBind

def discardValue (f : Result Unit) (ctx : Context) (s : Balances) : Except Error Balances :=
  match f ctx s with
  | .error e => .error e
  | .ok (_, t) => .ok t

abbrev Std.U64 := UInt64
abbrev u64 := 64
abbrev soroban_sdk.address.Address := StrKey.Address
abbrev soroban_sdk.env.Env := Unit
abbrev soroban_sdk.symbol.Symbol := String

def soroban_sdk.address.Address.require_auth (k : Address) : Result Unit :=
  fun ctx s => if ctx.authorized k then .ok ((), s) else .error .denied

def core.cmp.PartialEq.ne.trait_default (_ : Unit) (a b : Address) : Result Bool :=
  ret (decide (a ≠ b))

def massert (p : Bool) : Result Unit := fun _ s =>
  if p then .ok ((), s) else .error .sameAccount

def soroban_sdk.env.Env.storage (_ : Unit) : Result Unit := ret ()
def soroban_sdk.storage.Storage.persistent (_ : Unit) : Result Unit := ret ()
def soroban_sdk.storage.Persistent.get (_ _ _ _ : Unit) (k : Address) : Result (Option UInt64) :=
  fun _ s => .ok (s k, s)
def soroban_sdk.storage.Persistent.set (_ _ _ : Unit) (k : Address) (n : UInt64) : Result Unit :=
  fun _ s => .ok ((), fun a => if a = k then some n else s a)

def lift (v : α) : Result α := ret v
def core.option.Option.unwrap_or (x : Option UInt64) (n : UInt64) := x.getD n
def U64.checked_sub (x y : UInt64) : Except Error UInt64 :=
  if x.toNat < y.toNat then .error .insufficient else .ok (UInt64.ofNat (x.toNat - y.toNat))
def U64.checked_add (x y : UInt64) : Except Error UInt64 :=
  if x.toNat + y.toNat < 2^64 then .ok (UInt64.ofNat (x.toNat + y.toNat)) else .error .overflow
def core.option.Option.unwrap (x : Except Error UInt64) : Result UInt64 := fun _ s =>
  match x with
  | .ok n => .ok (n, s)
  | .error e => .error e

def toStr (s : String) := s
def soroban_sdk.symbol.Symbol.short (s : String) : Result String := ret s
def soroban_sdk.vec.Vec.new (_ _ _ : Unit) : Result Unit := ret ()
def soroban_sdk.env.Env.invoke_contract (_ _ : Unit) (k : Address) (name : String) (_ : Unit) :
    Result Unit := fun ctx s =>
  if ctx.invoke k name s then .ok ((), s) else .error .hookFailed

def soroban_sdk.address.Address.Insts.CoreCmpPartialEqAddress := ()
def soroban_env_common.error.Error.Insts.CoreFmtDebug := ()
def soroban_sdk.env.IntoVal.Blanket (_ _ : Unit) := ()
def soroban_sdk.env.FromVal.Blanket (_ _ : Unit) := ()
def soroban_sdk.env.Env.Insts.Soroban_env_commonEnvEnvNever := ()
def soroban_env_common.val.Val.Insts.Soroban_env_commonConvertTryFromValEnvAddressConversionErrorNever := ()
def U64.Insts.Soroban_env_commonConvertTryFromValEValErrorClause0_Clause0_Error (_ : Unit) := ()
def soroban_env_common.val.Val.Insts.Soroban_env_commonConvertTryFromValEU64ErrorClause0_Clause0_Error
    (_ : Unit) := ()
def soroban_env_common.val.Val.Insts.Soroban_env_commonConvertTryFromValEValConversionErrorClause0_Clause0_Error
    (_ : Unit) := ()
def Tuple.Insts.Soroban_env_commonConvertTryFromValEValConversionErrorClause0_Clause0_Error (_ : Unit) := ()

end Interpretation
end SorobanLean.Host.Transfer
#assert_module_standard_axioms
