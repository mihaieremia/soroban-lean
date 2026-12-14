module
public import Aeneas
public import SorobanLeanAeneas.CoreModels
public import SorobanLeanAeneas.SdkModels
public import SorobanLeanAeneas.Rounding
public import SorobanLeanAeneas.FixedPointMath.Types
@[expose] public section

/-! # External definitions for extracted `soroban-fixed-point-math` v1.3.0

All external functions are realized as total Lean definitions over `CoreModels`,
`SdkModels`, and `Rounding` (zero non-standard axioms). -/

open Aeneas Aeneas.Std Result ControlFlow Error
open SorobanLeanAeneas

def core.num.I64.checked_rem_euclid (a b : Std.I64) : Result (Option Std.I64) :=
  if b.val = 0 ∨ (a.val = -2^63 ∧ b.val = -1) then ok none
  else ok (IScalar.tryMkOpt .I64 (Int.emod a.val b.val))

def core.num.I128.checked_rem_euclid (a b : Std.I128) : Result (Option Std.I128) :=
  if b.val = 0 ∨ (a.val = -2^127 ∧ b.val = -1) then ok none
  else ok (IScalar.tryMkOpt .I128 (Int.emod a.val b.val))

def core.num.U64.checked_rem_euclid (a b : Std.U64) : Result (Option Std.U64) :=
  if b.val = 0 then ok none
  else ok (UScalar.tryMkOpt .U64 (a.val % b.val))

def core.num.U128.checked_rem_euclid (a b : Std.U128) : Result (Option Std.U128) :=
  if b.val = 0 then ok none
  else ok (UScalar.tryMkOpt .U128 (a.val % b.val))

def core.option.Option.Insts.Soroban_sdk_aeneas_shimUnwrapUnwrapOptimized.unwrap_optimized
    {T : Type _} (o : Option T) : Result T :=
  match o with
  | some x => ok x
  | none => fail .panic

def soroban_sdk_aeneas_shim.I256.Insts.CoreCloneClone.clone
    (a : soroban_sdk_aeneas_shim.I256) : Result soroban_sdk_aeneas_shim.I256 :=
  SdkModels.I256.clone a

def soroban_sdk_aeneas_shim.I256.from_i32
    (env : soroban_sdk_aeneas_shim.Env) (i : Std.I32) : Result soroban_sdk_aeneas_shim.I256 :=
  SdkModels.I256.from_i32 env i

def soroban_sdk_aeneas_shim.I256.from_i128
    (env : soroban_sdk_aeneas_shim.Env) (i : Std.I128) : Result soroban_sdk_aeneas_shim.I256 :=
  SdkModels.I256.from_i128 env i

def soroban_sdk_aeneas_shim.I256.to_i128
    (v : soroban_sdk_aeneas_shim.I256) : Result (Option Std.I128) :=
  SdkModels.I256.to_i128 v

def soroban_sdk_aeneas_shim.I256.add
    (a b : soroban_sdk_aeneas_shim.I256) : Result soroban_sdk_aeneas_shim.I256 :=
  SdkModels.I256.add a b

def soroban_sdk_aeneas_shim.I256.sub
    (a b : soroban_sdk_aeneas_shim.I256) : Result soroban_sdk_aeneas_shim.I256 :=
  SdkModels.I256.sub a b

def soroban_sdk_aeneas_shim.I256.mul
    (a b : soroban_sdk_aeneas_shim.I256) : Result soroban_sdk_aeneas_shim.I256 :=
  SdkModels.I256.mul a b

def soroban_sdk_aeneas_shim.I256.div
    (a b : soroban_sdk_aeneas_shim.I256) : Result soroban_sdk_aeneas_shim.I256 :=
  SdkModels.I256.div a b

def soroban_sdk_aeneas_shim.I256.rem_euclid
    (a b : soroban_sdk_aeneas_shim.I256) : Result soroban_sdk_aeneas_shim.I256 :=
  SdkModels.I256.rem_euclid a b

def soroban_sdk_aeneas_shim.I256.Insts.CoreCmpPartialEqI256.eq
    (a b : soroban_sdk_aeneas_shim.I256) : Result Bool :=
  SdkModels.I256.eq a b

def soroban_sdk_aeneas_shim.I256.Insts.CoreCmpPartialOrdI256.partial_cmp
    (a b : soroban_sdk_aeneas_shim.I256) : Result (Option Ordering) :=
  SdkModels.I256.partial_cmp a b

def soroban_sdk_aeneas_shim.U256.from_u32
    (env : soroban_sdk_aeneas_shim.Env) (u : Std.U32) : Result soroban_sdk_aeneas_shim.U256 :=
  SdkModels.U256.from_u32 env u

def soroban_sdk_aeneas_shim.U256.from_u128
    (env : soroban_sdk_aeneas_shim.Env) (u : Std.U128) : Result soroban_sdk_aeneas_shim.U256 :=
  SdkModels.U256.from_u128 env u

def soroban_sdk_aeneas_shim.U256.to_u128
    (v : soroban_sdk_aeneas_shim.U256) : Result (Option Std.U128) :=
  SdkModels.U256.to_u128 v

def soroban_sdk_aeneas_shim.U256.add
    (a b : soroban_sdk_aeneas_shim.U256) : Result soroban_sdk_aeneas_shim.U256 :=
  SdkModels.U256.add a b

def soroban_sdk_aeneas_shim.U256.mul
    (a b : soroban_sdk_aeneas_shim.U256) : Result soroban_sdk_aeneas_shim.U256 :=
  SdkModels.U256.mul a b

def soroban_sdk_aeneas_shim.U256.div
    (a b : soroban_sdk_aeneas_shim.U256) : Result soroban_sdk_aeneas_shim.U256 :=
  SdkModels.U256.div a b

def soroban_sdk_aeneas_shim.U256.rem_euclid
    (a b : soroban_sdk_aeneas_shim.U256) : Result soroban_sdk_aeneas_shim.U256 :=
  SdkModels.U256.rem_euclid a b

def soroban_sdk_aeneas_shim.U256.Insts.CoreCmpPartialEqU256.eq
    (a b : soroban_sdk_aeneas_shim.U256) : Result Bool :=
  SdkModels.U256.eq a b

def soroban_sdk_aeneas_shim.U256.Insts.CoreCmpPartialOrdU256.partial_cmp
    (a b : soroban_sdk_aeneas_shim.U256) : Result (Option Ordering) :=
  SdkModels.U256.partial_cmp a b
