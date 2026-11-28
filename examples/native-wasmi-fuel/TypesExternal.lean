module
public import Aeneas
@[expose] public section

open Aeneas Aeneas.Std

/- Opaque values represent store fields carried through a fuel update.
The shared engine pointer projects to its immutable value. -/

@[rust_type "core::num::niche_types::NonZeroU32Inner"]
def core.num.niche_types.NonZeroU32Inner := U32

@[rust_type "core::num::nonzero::NonZero"]
def core.num.nonzero.NonZero (_T : Type _) (_Clause0_NonZeroInner : Type _) := Nat

@[rust_type "alloc::collections::btree::map::BTreeMap"]
def alloc.collections.btree.map.BTreeMap (_K : Type _) (_V : Type _) (_A : Type _) := Nat

@[rust_type "alloc::sync::Arc"]
abbrev alloc.sync.Arc (T : Type _) := T

@[rust_type "spin::mutex::Mutex"]
def spin.mutex.Mutex (_T : Type _) (_R : Type _) := Nat

@[rust_type "spin::rwlock::RwLock"]
def spin.rwlock.RwLock (_T : Type _) (_R : Type _) := Nat

@[rust_type "wasmi_arena::dedup::DedupArena"]
def wasmi_arena.dedup.DedupArena (_Idx : Type _) (_T : Type _) := Nat

@[rust_type "wasmi_arena::guarded::GuardedEntity"]
def wasmi_arena.guarded.GuardedEntity (_GuardIdx : Type _) (_EntityIdx : Type _) := Nat

@[rust_type "wasmi_arena::Arena"]
def wasmi_arena.Arena (_Idx : Type _) (_T : Type _) := Nat

@[rust_type "wasmi_core::units::Pages"]
def wasmi_core.units.Pages := U32

@[rust_type "wasmi_core::untyped::UntypedValue"]
def wasmi_core.untyped.UntypedValue := U64

def NativeWasmiFuel.Code.externref.ExternObjectEntity := Nat

def NativeWasmiFuel.Code.func.TrampolineEntity (_T : Type _) := Nat

def NativeWasmiFuel.Code.module.init_expr.ExprOp := Nat

def NativeWasmiFuel.Code.store.ResourceLimiterQuery (_T : Type _) := Nat
