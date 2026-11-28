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

end Aeneas.Std
