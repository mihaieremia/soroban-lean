# Contract-facing citation gaps

A host import is citable when one theorem names its module and field, states the VM result, and does not take a hypothesis that restates that result. Integer imports `i/1` through `i/O` now have those theorems in `SorobanLean.Host.GuestInt256`. `SDK.Math` reduces each arithmetic wrapper to the matching `Host.Math` spec, including division by zero, invalid signed division, and shifts of 256 or more.

The gaps below are the contract-facing imports that do not yet have that shape. Scope in `coverage/proofs.json` stays `model`. Nothing here is `SorobanLean.Production.Corresponds`.

## Integers still short of the real host

- `host:obj_from_u64` (`i/_`) always allocates an object, including when the bits fit in 56 bits. That is the host's `add_host_object` wrapper, not the small `Val` codec. `obj_from_u64_small_is_object` states it. `host:obj_to_u64` (`i/0`) reads an object: `obj_to_u64_vm` agrees with `decode` off the inline tag, and `obj_to_u64_rejects_inline` rejects a small `U64Val`. `encode` and `decode` remain the separate small-value codec.
- A failed `readInt256` or `readU32` on imports `i/n` through `i/O` returns that error and does not apply the arithmetic. The theorems are `*_vm_left_decode_failure` and `*_vm_right_decode_failure`. The success theorems still quantify over wires that decode.
- Native `ethnum` agreement for unsigned checked add, sub, and mul stays in `examples/native-u256/Bridge.lean`. Signed `I256` was not extracted: `command -v aeneas` and `command -v charon` fail, and `AENEAS_HOME` is unset. See `SorobanLean.Host.NativeArithmetic`.

## Other guest imports

Each row is the reason a single hypothesis-free VM theorem is not stated yet. Existing `*_wire` theorems remain the model evidence.

- `context` getters `x/2`, `x/3`, `x/4`, `x/6`, `x/7`, and `x/8` are pinned to the caller-supplied ledger record. Passing no record is `internalError`. The record is not loaded from a host snapshot. `x/_`, `x/0`, `x/1`, and `x/5` are not these getters.
- `host:contract_event` (`x/1`) covers a decoded topic vector and data value. `diagnostic_log_drops_message` states that `x/_` leaves the event buffer unchanged. The shadow budget is not modeled.
- `map`, `vec`, bytes, strings, and symbols. Each dispatched import now has a theorem that names the field and states the reply on a decoded value, including the single-step decode failures. Metering is still outside. Key order for sparse maps remains a property of the decoded entries.
- `ledger`. `has`, `set`, and `remove` are the host operations. Imports `l/_`, `l/0`, `l/1`, `l/2`, `l/7`, and `l/f` preserve memory, and TTL extension preserves the stored value. An instance write leaves temporary and persistent slots unchanged. `try_update_pure_callback` says the callback cannot change the store except through the later `set`. Instance flush, recording-mode footprint growth, expired-entry restoration, and budget charges are not in this model.
- `call` (`d/_`, `d/0`). `call_vm` and `try_call_vm` state the VM result in terms of the callee, including recoverable `try_call` errors. `call_restored_vm` and `try_call_restored_vm` are the host that drops the callee state on failure. The callee remains a parameter. Callee authorization and ledger rollback stay in `LinkedLedger`.
- `buf`. Serialize and deserialize (`b/_`, `b/0`) stay on their existing XDR theorems. The other byte, string, and symbol imports name the field. Linear-memory bounds and the symbol charset stay inside those replies. Metering is outside.
- `crypto`. Hash, Ed25519, ECDSA, BLS12-381, BN254, Poseidon, and ML-DSA imports that the guest modules dispatch are pinned to the Lean function. They do not equal the pinned Rust crate. Scalar-field imports `c/h` through `c/l` and `c/s` through `c/w` stay in `GuestScalarField`. Resource charges are outside.
- `address`. `require_auth_source_account_vm` (`a/0`) and `require_auth_for_args_source_account_vm` (`a/_`) cover the source-account success and failure cases. `authorize_as_curr_contract_vm` (`a/3`) only registers invoker grants. Signatures, nonces, classic and delegated signers, nested frames, and imports `a/1`, `a/2`, and `a/4` through `a/a` stay in their own modules.
- `prng` (4). `reseed_wire`, `bytes_wire`, `range_wire`, and `shuffle_wire` name `p/_`, `p/0`, `p/1`, and `p/2`. Base-seed derivation and host fuel stay outside those theorems.
- `test` (1). The test-only import is not a contract operation. Its model theorem stays as registered.

## Not contract calls

The 18 SAC handlers each have a `*_result` theorem: the right argument list is that handler's `Except`, and any other list is `hostError 2 9`. `invoke_contract_commits_or_preserves`, `create_contract_commits_or_preserves`, `create_contract_v2_commits_or_preserves`, and `upload_contract_wasm_commits_or_preserves` commit the ledger on success and keep it on failure. i64 add, sub, mul, div, and rem already have specs. None of these is `Production.Corresponds`. `i128` and `u64` addition inside contract Wasm is usually an `i64` operator, not a host import.
