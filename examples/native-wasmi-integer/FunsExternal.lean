module
public import Aeneas
@[expose] public section


/- Rust's wrapping remainder panics at zero and returns zero for the signed
   minimum modulo -1. The pinned Aeneas backend already provides that exact
   behavior as its scalar remainder operation. These aliases link the Rust
   standard-library symbols that Aeneas does not recognize by name. -/

namespace Aeneas.Std

def core.num.I32.wrapping_rem (x y : I32) : Result I32 := IScalar.rem x y
def core.num.I64.wrapping_rem (x y : I64) : Result I64 := IScalar.rem x y
def core.num.U32.wrapping_rem (x y : U32) : Result U32 := UScalar.rem x y
def core.num.U64.wrapping_rem (x y : U64) : Result U64 := UScalar.rem x y

/-- Rust's integer bit counts return a u32 regardless of input width. -/
def core.num.I32.trailing_zeros (x : I32) : Result U32 := .ok ⟨x.bv.ctz.toNat⟩
def core.num.I64.trailing_zeros (x : I64) : Result U32 := .ok ⟨x.bv.ctz.toNat⟩
def core.num.I32.count_ones (x : I32) : Result U32 := .ok ⟨x.bv.cpop.toNat⟩
def core.num.I64.count_ones (x : I64) : Result U32 := .ok ⟨x.bv.cpop.toNat⟩

end Aeneas.Std
