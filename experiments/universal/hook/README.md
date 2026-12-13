# Trace gate and lifecycle helper

[Hook.lean](Hook.lean) composes the projected gate, counter restoration and
the secondary borrow inside the lifecycle helper. It uses the literal x.3
name and empty argument array on entry, and the result or error on return.
With no intervening mutation an enabled gate guarantees the second borrow
can proceed. The callback sees the incremented count. On return the helper
releases its own guard from the count supplied by the callback.

The [runner](check.py) requires a rejection when the name in the expected
event is changed. The proof leaves the dynamic callback arbitrary and
requires its normal return to retain the host's shared guard.
