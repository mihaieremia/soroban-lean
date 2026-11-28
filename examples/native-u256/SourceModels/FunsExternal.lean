module
public import Aeneas
public import NativeU256.Code.Types

@[expose] public section

open Aeneas.Std

namespace core.mem.maybe_uninit.MaybeUninit

def uninit (α : Type) : Result (core.mem.maybe_uninit.MaybeUninit α) := .ok none

def write {α : Type} (_slot : core.mem.maybe_uninit.MaybeUninit α) (value : α) :
    Result (α × (α → core.mem.maybe_uninit.MaybeUninit α)) := .ok (value, some)

def assume_init {α : Type} : core.mem.maybe_uninit.MaybeUninit α → Result α
  | some value => .ok value
  | none => .fail .panic

end core.mem.maybe_uninit.MaybeUninit

/-- The borrowed primitive operator forwards to the value operator. -/
def Shared0U128.Insts.CoreOpsBitBitAndU128U128.bitand (lhs rhs : U128) : Result U128 :=
  .ok (lhs &&& rhs)

/-- The borrowed primitive operator forwards to the value operator. -/
def Shared0U128.Insts.CoreOpsBitShrU32U128.shr (lhs : U128) (rhs : U32) : Result U128 :=
  lhs >>> rhs
