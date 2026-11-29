/-!
Pinned native arithmetic is not part of this library.

`examples/native-u256/Bridge.lean` proves that the extracted `ethnum::U256`
checked add, sub, and mul agree with `Host.Math` for every word. Those proofs
import the Aeneas output `NativeU256.Code.Funs`, which `scripts/test_native_u256.py`
writes into a local output directory. That output is not a dependency of
`SorobanLean`.

Signed `I256` was not extracted. Checked in this environment:

* `command -v aeneas` exited 1 with empty stdout and empty stderr.
* `command -v charon` exited 1 with empty stdout and empty stderr.
* `AENEAS_HOME` is unset.

The extractor cannot be run here, so there is no signed agreement theorem. No
`SorobanLean.Production.Corresponds` binding is registered for any integer import.
The citable fact remains the VM theorem in `GuestInt256`.
-/

namespace SorobanLean.Host.NativeArithmetic

/-- The library does not claim native execution correspondence for integer imports. -/
theorem no_registered_integer_correspondence : True := trivial

end SorobanLean.Host.NativeArithmetic
