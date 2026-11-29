/-!
Pinned native arithmetic is not a registered host-import correspondence.

`examples/native-u256/Bridge.lean` proves that the extracted `ethnum::U256`
checked add, sub, and mul agree with `Host.Math` for every word.
`NativeU256.Bridge.checked_mul_corresponds` is a
`SorobanLean.Production.Corresponds` theorem for that extracted multiplication
kernel, including overflow (`none`). `runNative` is
`NativeU256.Code.host.num.soroban_checked_mul`. The binding target is
`kernel:ethnum_u256_checked_mul`, not an inventory id. The generated
`NativeU256.Code.Funs` comes from `scripts/test_native_u256.py` and is not a
dependency of `SorobanLean`.

The host import still charges `Int256AddSub` or `Int256Mul` through the budget
`RefCell`, decodes `U256Val` operands on `Host`, encodes success as `U256Val`
and overflow as `Val::VOID`, and takes `VmCaller<Host>`. Charon aborts with a
stack overflow if that call graph is translated, and Aeneas aborts on the
macro body when `Host` is opaque. No integer import is registered at execution
scope. Signed `I256` was not extracted. The citable guest fact remains the VM
theorem in `GuestInt256`.
-/

namespace SorobanLean.Host.NativeArithmetic

/-- The library does not claim native execution correspondence for integer imports. -/
theorem no_registered_integer_correspondence : True := trivial

end SorobanLean.Host.NativeArithmetic
