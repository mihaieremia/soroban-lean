# U256 addition dispatcher entry and refill

The protocol-30 Wasmi dispatchers for `i/n` and `i/H` settle consumed fuel and charge `DispatchHostFunction` before validating either operand. The nullable `i/H` import first checks the live ledger's protocol against its minimum of 26. The trapping `i/n` import has no dispatcher protocol guard.

`classify_erases` links the wrapper to the existing U256 ABI proof. An argument validation trap or a return validation or marshalling trap exits immediately. A typed Host error becomes a pending trap. A successfully marshalled value becomes a pending return. Both pending paths recover the caller and refill from the same budget cell after the ABI body. The refill error, if any, takes precedence over that pending outcome.

Run `scripts/test_native_u256_dispatch.py` with the audited U256 ABI and x/2 dispatch evidence directories. The checker checks the actual U256 dispatch LLBC roots and archived source digests, checks inherited evidence, and replays the shared fuel, dispatch charge, U256 ABI and wrapper Lean sources together using one budget definition set.

The wrapper takes the projected live ledger protocol read and an admitted Wasmi caller. It assumes the existing U256 ABI frame and Host projections and disabled diagnostics and tracing. It ends after dispatcher refill. Outer invocation settlement, export selection and contract rollback are outside this proof.
