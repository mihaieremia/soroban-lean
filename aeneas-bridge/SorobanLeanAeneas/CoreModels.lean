module
public import Aeneas
@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow

/-! # Shared external models for the Rust core library

Canonical models for Rust `core` operations that the pinned Aeneas standard
library leaves external, shared across all extracted Soroban crates.
-/

/-- `bool::then_some`: `Some(t)` if the flag is true, else `None`. -/
def core.bool.Bool.then_some {T : Type _} (b : Bool) (t : T) : Result (Option T) :=
  ok (if b then some t else none)

/-- `i128::checked_pow`: the exact power when it fits `i128`, else `None`. -/
def core.num.I128.checked_pow (x : Std.I128) (e : Std.U32) : Result (Option Std.I128) :=
  ok (IScalar.tryMkOpt .I128 (x.val ^ e.val))

/-- `i128::saturating_mul`: the exact product clamped to `[i128::MIN, i128::MAX]`. -/
def core.num.I128.saturating_mul (a b : Std.I128) : Result Std.I128 :=
  IScalar.tryMk .I128 (max (-2^127) (min (2^127 - 1) (a.val * b.val)))

/-- `u32::abs_diff`: `|a - b|`, which always fits. -/
def core.num.U32.abs_diff (a b : Std.U32) : Result Std.U32 :=
  UScalar.tryMk .U32 (if b.val ≤ a.val then a.val - b.val else b.val - a.val)

/-- `u128::isqrt`: the floor square root (`Nat.sqrt`), which always fits `u128`. -/
def core.num.U128.isqrt (a : Std.U128) : Result Std.U128 :=
  UScalar.tryMk .U128 (Nat.sqrt a.val)

/-- `u128::pow`: exact power, trapping on overflow. -/
def core.num.U128.pow (x : Std.U128) (e : Std.U32) : Result Std.U128 :=
  UScalar.tryMk .U128 (x.val ^ e.val)

/-- `impl From<u32> for i128`: the same integer (always fits). -/
def I128.Insts.CoreConvertFromU32.from (x : Std.U32) : Result Std.I128 :=
  IScalar.tryMk .I128 (x.val : Int)

/-- `impl From<u64> for i128`: the same integer (always fits). -/
def I128.Insts.CoreConvertFromU64.from (x : Std.U64) : Result Std.I128 :=
  IScalar.tryMk .I128 (x.val : Int)

/-- `Range::contains`: `start <= item && item < end` (short-circuiting). -/
def core.ops.range.Range.contains {Idx : Type _} {U : Type _}
    (_ : core.cmp.PartialOrd Idx Idx) (idxU : core.cmp.PartialOrd Idx U)
    (uIdx : core.cmp.PartialOrd U Idx) (r : core.ops.range.Range Idx) (item : U) :
    Result Bool := do
  let lo ← idxU.le r.start item
  if lo then uIdx.lt item r.«end» else ok false

/-- `RangeInclusive::contains`: `start <= item` and `item <= end` (exclusive once exhausted). -/
def core.ops.range.RangeInclusive.contains {Idx : Type _} {U : Type _}
    (_ : core.cmp.PartialOrd Idx Idx) (idxU : core.cmp.PartialOrd Idx U)
    (uIdx : core.cmp.PartialOrd U Idx) (r : core.ops.range.RangeInclusive Idx) (item : U) :
    Result Bool := do
  let lo ← idxU.le r.start item
  if lo then
    if r.exhausted then uIdx.lt item r.«end» else uIdx.le item r.«end»
  else ok false

def core.option.Option.as_ref {T : Type _} (o : Option T) : Result (Option T) :=
  ok o

def core.option.Option.unwrap_or_else {T : Type _} {F : Type _}
    (inst : core.ops.function.FnOnce F Unit T) (o : Option T) (f : F) : Result T :=
  match o with
  | some x => ok x
  | none => inst.call_once f ()

def core.option.Option.map_or {T : Type _} {U : Type _} {F : Type _}
    (inst : core.ops.function.FnOnce F T U) (o : Option T) (default : U) (f : F) : Result U :=
  match o with
  | some x => inst.call_once f x
  | none => ok default

def core.option.Option.and_then {T : Type _} {U : Type _} {F : Type _}
    (inst : core.ops.function.FnOnce F T (Option U)) (o : Option T) (f : F) :
    Result (Option U) :=
  match o with
  | some x => inst.call_once f x
  | none => ok none

def core.option.Option.filter {T : Type _} {P : Type _}
    (inst : core.ops.function.FnOnce P T Bool) (o : Option T) (p : P) : Result (Option T) :=
  match o with
  | none => ok none
  | some x => do
    let keep ← inst.call_once p x
    if keep then ok (some x) else ok none

def core.option.Option.Insts.CoreCmpPartialEqOption.eq {T : Type _}
    (cmpPartialEqInst : core.cmp.PartialEq T T) (a b : Option T) : Result Bool :=
  match a, b with
  | none, none => ok true
  | some x, some y => cmpPartialEqInst.eq x y
  | _, _ => ok false

/-- The `?` operator on `Option`: continue with the value, or break with `None`. -/
def core.option.Option.Insts.CoreOpsTry_traitTry.branch {T : Type _} (o : Option T) :
    Result (core.ops.control_flow.ControlFlow (Option Never) T) :=
  match o with
  | some x => ok (.Continue x)
  | none => ok (.Break none)

def core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
    (T : Type _) (_ : Option Never) : Result (Option T) :=
  ok none

/-- `Iterator::all`: calls the predicate on each item front to back and stops at the first `false`. -/
def core.iter.traits.iterator.Iterator.all.default
    {Self : Type _} {F : Type _} {Item : Type _}
    (it : core.iter.traits.iterator.Iterator Self Item)
    (fm : core.ops.function.FnMut F Item Bool) (s : Self) (f : F) : Result (Bool × Self) :=
  loop (fun (p : Self × F) => do
      let (o, s1) ← it.next p.1
      match o with
      | none => ok (ControlFlow.done (true, s1))
      | some x => do
        let (b, f1) ← fm.call_mut p.2 x
        if b then ok (ControlFlow.cont (s1, f1)) else ok (ControlFlow.done (false, s1)))
    (s, f)

/-- `Iterator::find`: the first item (front to back) satisfying the predicate, or `None`. -/
def core.iter.traits.iterator.Iterator.find.default
    {Self : Type _} {P : Type _} {Item : Type _}
    (it : core.iter.traits.iterator.Iterator Self Item)
    (fm : core.ops.function.FnMut P Item Bool) (s : Self) (f : P) :
    Result (Option Item × Self) :=
  loop (fun (p : Self × P) => do
      let (o, s1) ← it.next p.1
      match o with
      | none => ok (ControlFlow.done (none, s1))
      | some x => do
        let (b, f1) ← fm.call_mut p.2 x
        if b then ok (ControlFlow.done (some x, s1)) else ok (ControlFlow.cont (s1, f1)))
    (s, f)
