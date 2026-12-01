# Proof and fixture reference

Run commands from the repository root. The coverage inventory records the upstream revisions used by the fixtures.

- [Build Lean and audit coverage](#build-and-check-proofs)
- [Compare host and Wasm behavior](#run-the-checked-credit-wasm)
- [Check linked contracts](#check-a-vault-proof-composed-with-a-token-specification)
- [Check Stellar Asset Contract calls](#check-wasm-calls-to-a-native-stellar-asset-contract)
- [Set up Charon and Aeneas](#extract-rust-code-to-lean)
- [Check selected native Rust routines](#prove-the-pinned-rust-ledger-deadlines)
- [Check exact Wasm artifacts](#check-compiled-artifacts)
- [Check a linked SDK vault and token](../examples/sdk-token-vault/README.md)

## Build and check proofs

Use the Lean toolchain in `lean-toolchain` and Python 3.10 or later.

```sh
lake build
python3 scripts/coverage.py --check
```

Import `SorobanLean` for the full library or import individual modules. `SorobanLean.SDK` modules reuse the host models for arithmetic, byte buffers, ledger metadata, and storage. `SorobanLean.Host.Auth` models invocation matching for one selected authorization tracker. `SorobanLean.Wasm.Integer` and `SorobanLean.Wasm.Memory` provide theorems on decoded operands.

Import `SorobanLean.SDK.Address` for the `Address::require_auth` and `Address::require_auth_for_args` wrappers. The source-account theorems identify the matching tracker and the fresh node each call consumes. The explicit-argument wrapper preserves the current contract and function while matching the supplied arguments.

Import `SorobanLean.SDK.Storage` for the `update` and `try_update` wrappers. With pure callbacks and codecs, the theorems cover the read, callback, and write order. Successful writes preserve existing persistent or temporary TTLs and assign the minimum TTL to new slots of those durability classes. A callback rejection leaves storage in its original state.

## Track coverage

`coverage/protocol-30.json` records the upstream source hashes and the targets derived from those sources. It tracks the guest host imports, native Stellar Asset Contract handlers, top-level host operations, and operator kinds in the accepted Wasm feature profile. Regenerate it with `scripts/generate_inventory.py` and the four upstream inputs listed in the manifest.

```sh
python3 scripts/coverage.py --missing
python3 scripts/coverage.py --require-complete
```

Register model-level evidence in `coverage/proofs.json`. Each entry names the target and the Lean theorems that cover it. The checker builds the Lean library and checks each registered theorem's axiom dependencies. Model evidence covers decoded operations and selected VM transitions.

An execution entry also supplies a `correspondence` theorem. The checker requires a closed `SorobanLean.Production.Corresponds` statement over the target's reviewed binding. Binding names follow the inventory, such as `SorobanLean.Production.Protocol30.Host.get_ledger_version` for `host:get_ledger_version`. The binding's type must match the target and the protocol, host revision, Wasmi, and wasmparser pins in the inventory. The theorem must cover every input and native start state in the binding, with a total initial projection and matching observations and related final states in both directions.

Review each binding's domains, observations, and native source connection before registering it. Include errors, resource accounting, and relevant state effects in the production binding. The full-coverage gate requires an audited correspondence theorem for every eligible target. Replay the gate's Lean regression cases with `lake env lean examples/production-audit/ProofAudit.lean`.

## Run the checked-credit Wasm

Build the fixture, Lean runner, and pinned host oracle.

```sh
(cd examples/checked-credit && stellar contract build --locked)
lake build soroban-vm
cargo build --locked --manifest-path tools/host-oracle/Cargo.toml
python3 scripts/test_vm.py \
	--wasm examples/checked-credit/target/wasm32v1-none/release/checked_credit.wasm \
	--oracle tools/host-oracle/target/debug/soroban-host-oracle \
	--lean .lake/build/bin/soroban-vm
```

The Lean runner loads the binary, checks Wasm types and the Soroban interface version, links the supported imports, and executes the named export. It implements the Soroban U64 ABI and the two U64 object imports used by the fixture. The script compares result values and overflow traps against the exact host revision in the coverage inventory.

The Lean runner uses a step limit and configured allocation caps. All 201 guest imports have model evidence. Exact production CPU and memory accounting and execution correspondence remain open.

`Wasm.VM.Terminates` describes terminal evaluator derivations, including trapped executions. Lean proves that a derivation agrees with the runner at any sufficient step bound and that any two terminal derivations agree. Once a proof connects a native transition system to the Lean model, `ForwardSimulation.matches_completed_run` transports an existing completed Lean run to matching native observations. Its hypotheses still require proofs of native stepping, initialization, and observation matching.

`BudgetDispatch` models the cost-type dispatcher, normal and shadow accounting, and CPU-before-memory errors. `BudgetFuel` models Wasmi fuel refill and settlement. Run `lake build SorobanLean.Host.BudgetDispatchVectors` to check the 95 cost-input classifications and seven pinned Rust transition fixtures with Lean.

## Compare storage transactions

Build the storage fixture and use the runner and host oracle from the preceding section.

```sh
(cd examples/storage-ledger && stellar contract build --locked)
python3 scripts/test_storage.py \
	--wasm examples/storage-ledger/target/wasm32v1-none/release/storage_ledger.wasm \
	--oracle tools/host-oracle/target/debug/soroban-host-oracle \
	--lean .lake/build/bin/soroban-vm
```

The sequence runner commits storage after each successful invocation and retains the previous store if the call fails. Each call gets a fresh table of relative object handles. The fixture uses U64 keys and values for persistent, temporary, and instance storage. It also covers both per-key TTL imports and checks that overwrites and inserts roll back after a trap.

The comparison uses the pinned host's fixed test ledger and recording footprint. Lean uses the same ledger settings and a read-write footprint for the fixture. The library adapter also accepts a caller-supplied footprint. The exercise covers the tested results and ledger state observations. Production metering, state restoration, and proof of correspondence to the native host remain open.

## Compare source-account authorization

Build the authorization fixture and use the same Lean runner and pinned host oracle.

```sh
(cd examples/auth-guard && stellar contract build --locked)
python3 scripts/test_auth.py \
	--wasm examples/auth-guard/target/wasm32v1-none/release/auth_guard.wasm \
	--oracle tools/host-oracle/target/debug/soroban-host-oracle \
	--lean .lake/build/bin/soroban-vm
```

Both runners accept `--auth <wasm> <export> <source|other> <grants> [<u64>...]`. The selected account is the first contract argument. Use `-` for no grants or quote a list such as `'check_twice:source,41|check_twice:source,41'`. Each grant specifies a root function and ordered arguments. Grant arguments accept either account alias or a decimal U64.

The fixture compares exact and projected argument matching and consumption of matching source-account grants. It assumes an authenticated transaction source and uses a single contract frame. Signature and nonce handling, nested cross-contract execution, and production correspondence remain open.

## Compare U256 and I256 behavior

```sh
(cd examples/int256-abi && stellar contract build --locked)
python3 scripts/test_int256.py \
	--wasm examples/int256-abi/target/wasm32v1-none/release/int256_abi.wasm \
	--oracle tools/host-oracle/target/debug/soroban-host-oracle \
	--lean .lake/build/bin/soroban-vm
```

The SDK 29.0.1 fixture calls all 38 Protocol 30 U256 and I256 imports. The comparisons exercise limb order, big-endian serialization, inline and object tags, overflow, checked results, signed division and remainder, and shifts. The Lean adapter uses the same arithmetic and codec models as the proof library.

Both runners accept `--int256 <wasm> <export> [<type>:<value>...]`. Use decimal for `u32`, `u64`, `i64`, `u128`, `i128`, `timepoint`, and `duration`. Use exactly 64 hexadecimal digits for the big-endian bits of `u256` or `i256`, including two's complement for negative values. Use an even number of hexadecimal digits for `bytes` and `string`. A checked operation that returns `None` appears as a successful result of type `void`.

## Compare U128, I128, timepoint, and duration

```sh
(cd examples/numeric-abi && stellar contract build --locked)
python3 scripts/test_numeric_abi.py \
	--wasm examples/numeric-abi/target/wasm32v1-none/release/numeric_abi.wasm \
	--oracle tools/host-oracle/target/debug/soroban-host-oracle \
	--lean .lake/build/bin/soroban-vm
```

`SorobanLean.Host.ScalarCodec` proves how the signed and unsigned 128-bit values split into two 64-bit limbs. The fixture checks all ten corresponding integer and time imports, including numeric extrema and the exact points where a value switches from inline encoding to a host object. The raw host constructors allocate typed objects even for values that can fit in a small `Val`.

## Compare byte buffers and memory transfers

```sh
(cd examples/bytes-buffer && stellar contract build --locked)
python3 scripts/test_bytes.py \
	--wasm examples/bytes-buffer/target/wasm32v1-none/release/bytes_buffer.wasm \
	--oracle tools/host-oracle/target/debug/soroban-host-oracle \
	--lean .lake/build/bin/soroban-vm
```

The SDK fixture covers 17 host imports for byte-buffer access and updates, memory transfers, and byte/string conversion. The Lean models cover bounds and error precedence, zero-filled growth, and the data copied into or out of linear memory. Both runners use hexadecimal for typed `string` values so the comparison preserves their original bytes.

`SorobanLean.SDK.Bytes` provides proofs for decoded `Bytes` and `BytesN` operations. The checked wrappers distinguish an ordinary `None` return from a failed SDK call. `BytesN` carries its expected length in the type.

## Compare vectors and object ordering

```sh
(cd examples/vector-abi && stellar contract build --locked)
python3 scripts/test_vector_abi.py \
	--wasm examples/vector-abi/target/wasm32v1-none/release/vector_abi.wasm \
	--oracle tools/host-oracle/target/debug/soroban-host-oracle \
	--lean .lake/build/bin/soroban-vm
```

The fixture calls all 19 vector imports and `obj_cmp`. It checks immutable updates, nested values, bounds, little-endian guest memory transfers, and the pinned binary search's choice among duplicates. Object values returned to the guest get fresh relative handles while keeping their original tag.

The decoded SDK model in `SorobanLean.SDK.Vector` checks the outer type when converting to `Vec<T>`. Its `try_iter` proofs show that both ends decode the selected element and advance even when conversion fails. The module also proves that a failed pop conversion preserves the input vector. Run the nested-vector examples with `lake env lean examples/vector-abi/SDKProof.lean` after `lake build`.

Pass vectors to the typed command as `vec:["u32:7","bytes:00ff","vec:[]"]`. The result uses a JSON array of typed values. The model supports the value variants declared in `RuntimeVal`. Metering and additional XDR value variants remain open.

## Compare maps and symbols

```sh
(cd examples/map-abi && stellar contract build --locked)
python3 scripts/test_map_abi.py \
	--wasm examples/map-abi/target/wasm32v1-none/release/map_abi.wasm \
	--oracle tools/host-oracle/target/debug/soroban-host-oracle \
	--lean .lake/build/bin/soroban-vm
```

The fixture covers all 14 map imports and the four symbol imports. It checks mutation, nested keys and values, object aliases, symbol encoding, and dense and sparse memory transfers. Dense construction keeps `Void` values. Sparse construction drops them while still checking the order of every key. Sparse unpacking emits `Void` for absent keys.

`SorobanLean.SDK.Map` adds proofs for checked lookup and removal, construction by repeated inserts, and ordered iteration with typed key and value conversion.

Pass maps to the typed command as `map:[["symbol:account","u64:7"]]`. Map entries must be in Stellar key order and each key must be unique. The order compares keys and values recursively, including nested maps. A symbol argument uses `symbol:Name_1`. Metering and additional XDR value variants remain open.

## Compare ledger context getters

```sh
(cd examples/ledger-context && stellar contract build --locked)
python3 scripts/test_ledger_context.py \
	--wasm examples/ledger-context/target/wasm32v1-none/release/ledger_context.wasm \
	--oracle tools/host-oracle/target/debug/soroban-host-oracle \
	--lean .lake/build/bin/soroban-vm
```

The fixture reads the ledger protocol, sequence, timestamp, network ID, current contract address, and maximum live-until ledger. It also checks the SDK's `Storage::max_ttl()` result. The test supplies eight ledger contexts, including timestamps that require object encoding and a live-until calculation that overflows `u32`. The model distinguishes contract and account addresses even though they share a guest ABI tag.

`SorobanLean.SDK.Ledger` models how the SDK reads these values. For `Storage::max_ttl()`, it proves the relationship between the SDK's relative TTL and the host's absolute live-until ledger.

## Compare authorized ledger transactions

```sh
(cd examples/authorized-ledger && stellar contract build --locked)
python3 scripts/test_authorized_ledger.py \
	--wasm examples/authorized-ledger/target/wasm32v1-none/release/authorized_ledger.wasm \
	--oracle tools/host-oracle/target/debug/soroban-host-oracle \
	--lean .lake/build/bin/soroban-vm
```

`SorobanLean.Host.GuestLedger` runs the supported authorization, storage, and integer imports in one invocation. The adapters share a relative object table. The store holds decoded values and each new call encodes its own handles. A trap discards changes to the store, and the next call starts with a fresh object table and authorization frame.

The fixture stores U256 balances at U64 persistent keys. It checks exact full-frame grants and grants that authorize just the amount. The sequences observe storage after successful credits, authorization failures after a write, and arithmetic traps after a write.

Both runners accept `--ledger <wasm> '<function>@<grants>@<args>' ...`. Each argument list contains comma-separated typed values. Add `address:source` or `address:other` to the scalar types used by `--int256`. Use `-` for no grants or `function=typedArg,typedArg` for a grant. Join multiple grants in a step with `|`. Each result uses the typed JSON format from `--int256`.

The authorization fixture uses one contract and an authenticated transaction source. Production correspondence, metering, ledger restoration, other credential types, and nested contracts remain open.

## Compare typed storage keys and values

```sh
(cd examples/typed-storage && stellar contract build --locked)
python3 scripts/test_typed_storage.py \
	--wasm examples/typed-storage/target/wasm32v1-none/release/typed_storage.wasm \
	--oracle tools/host-oracle/target/debug/soroban-host-oracle \
	--lean .lake/build/bin/soroban-vm
```

Storage slots include contract identity, durability, and the decoded key. The fixture checks symbols, numeric type distinctions, addresses, bytes, nested vectors and maps, and SDK-defined struct keys. Equal keys share a slot even when the guest represents them with different object handles. Instance reads preserve a value's object representation within the same invocation and return fresh handles. The committed snapshot contains decoded values, which are encoded afresh in later invocations.

In `--ledger`, use `'@ttl@persistent@symbol:KEY'` or `'@ttl@temporary@u128:123'` to inspect a key's inclusive live-until ledger. The observer accepts one complete typed key, including the vector and map formats.

## Compare contract instance and code TTLs

```sh
(cd examples/contract-ttl && stellar contract build --locked)
python3 scripts/test_contract_ttl.py \
	--wasm examples/contract-ttl/target/wasm32v1-none/release/contract_ttl.wasm \
	--oracle tools/host-oracle/target/debug/soroban-host-oracle \
	--lean .lake/build/bin/soroban-vm
```

The fixture calls all five instance and code extension imports. It checks scope, thresholds, extension caps, and rollback after a trap. The Lean model also describes how Stellar Asset and external-reference executables resolve code TTLs. The differential fixture registers one Wasm contract and compares its instance and code lifetimes.

Use `--contract-ttl <wasm> '@ttl' 'instance@u32:4095,u32:5000' '@ttl'` with the fixture to inspect the two entries and observe an instance-only extension.

## Compare ScVal XDR, strings, and contract errors

```sh
(cd examples/xdr-values && stellar contract build --locked)
python3 scripts/test_xdr_values.py \
	--wasm examples/xdr-values/target/wasm32v1-none/release/xdr_values.wasm \
	--oracle tools/host-oracle/target/debug/soroban-host-oracle \
	--lean .lake/build/bin/soroban-vm
```

The fixture compares ScVal serialization and deserialization, three string imports, and explicit contract failure. The codec models the scalar, byte, string, symbol, vector, map, address, and executable-tag variants represented by the runner. The tests cover malformed XDR, representation limits, and the error returned when a contract invocation fails.

Use `i32:<signed decimal>` or `error:<kind>/<code>` for typed arguments. Error kind and code are decimal, with kind zero identifying contract errors.

## Compare contract events and diagnostics

```sh
(cd examples/contract-events && stellar contract build --locked)
python3 scripts/test_events.py \
	--wasm examples/contract-events/target/wasm32v1-none/release/contract_events.wasm \
	--oracle tools/host-oracle/target/debug/soroban-host-oracle \
	--lean .lake/build/bin/soroban-vm
```

`GuestLedger.runOnLedgerWithEvents` returns each successful invocation's public events in submission order, with the emitting contract ID and decoded topics and data. Failed calls leave the ledger available to later requests and contribute no public events. The native fixture enables diagnostics and checks the same public event projection. Shadow-budget accounting and the contents of diagnostic events are outside this model.

Both runners accept `--events <wasm> <export>:<u64>,... ...`. Use a trailing colon for an export that takes no arguments.

## Compare account and contract StrKeys

```sh
(cd examples/strkey-address && stellar contract build --locked)
python3 scripts/test_strkey_address.py \
	--wasm examples/strkey-address/target/wasm32v1-none/release/strkey_address.wasm \
	--oracle tools/host-oracle/target/debug/soroban-host-oracle \
	--lean .lake/build/bin/soroban-vm
```

`SorobanLean.Host.StrKey` proves round-trip and canonical decoding for `G` account and `C` contract addresses. The fixture compares byte and string inputs, canonical formatting, and rejected checksums, lengths, and versions. Muxed addresses use separate host imports and object types.

## Compare muxed addresses

```sh
wat2wasm --enable-annotations examples/muxed-address/contract.wat -o muxed-address.wasm
python3 scripts/test_muxed_address.py \
	--wasm muxed-address.wasm \
	--oracle tools/host-oracle/target/debug/soroban-host-oracle \
	--lean .lake/build/bin/soroban-vm
```

The fixture exercises all four muxed address imports, the `M` and `W` StrKey formats, ABI tag 78, XDR, and value ordering. For typed arguments use `muxed-account:<64 hex>:<decimal id>` or `muxed-contract:<64 hex>:<decimal id>`. This format also works inside vector and map arguments.

Muxed addresses can be stored as values. A temporary or persistent storage key containing one fails immediately. Instance storage allows the key during the invocation and rejects commit if the key remains. The model checks this boundary for invocations started from valid committed ledger state.

## Compare Protocol 30 PRNG behavior

```sh
(cd examples/prng && stellar contract build --locked)
python3 scripts/test_prng.py \
	--wasm examples/prng/target/wasm32v1-none/release/prng.wasm \
	--oracle tools/host-oracle/target/debug/soroban-host-oracle \
	--lean .lake/build/bin/soroban-vm
```

The fixture exercises all four PRNG imports. The model uses the pinned ChaCha20 stream, HMAC-SHA256 reseeding, lazy frame derivation, inclusive integer sampling, and Fisher–Yates shuffle. The proofs cover stream position, byte length, range bounds, and preservation of the shuffled values. [Rust reference vectors](../tools/prng-reference/README.md)

Use `--prng <64-hex-digit base seed> <wasm> <export> [<type>:<value>...]` for an invocation with a deterministic transaction seed. Each invocation starts with the supplied base stream. The executable model bounds sample retries and byte allocations. Production CPU and memory charges and nested-frame execution remain open.

## Compare a U256 vault quote with SDK structs

```sh
(cd examples/vault-quote && stellar contract build --locked)
lake build soroban-vm
cargo build --locked --manifest-path tools/host-oracle/Cargo.toml
python3 scripts/test_vault_quote.py \
	--wasm examples/vault-quote/target/wasm32v1-none/release/vault_quote.wasm \
	--oracle tools/host-oracle/target/debug/soroban-host-oracle \
	--lean .lake/build/bin/soroban-vm
lake env lean examples/vault-quote/QuoteProof.lean
```

The SDK contract receives `Market` and `Position` structs and returns a `Quote` struct. It computes the asset numerator in U256, rounds the gross redemption down, rounds the basis-point fee up, and subtracts the fee. The comparisons exercise the compiled Wasm with independent integer expectations, including a 256-bit product, inline and object values, and rejected inputs.

The Lean proof uses the host U256 model to verify the exact formula for valid inputs, the gross and fee bounds, and conservation. Use `soroban-vm --inspect <wasm>` to list the host imports and guest exports of another compiled contract.

## Compare SHA-256 and Keccak-256

```sh
(cd examples/hash-abi && stellar contract build --locked)
python3 scripts/test_hash_abi.py \
	--wasm examples/hash-abi/target/wasm32v1-none/release/hash_abi.wasm \
	--oracle tools/host-oracle/target/debug/soroban-host-oracle \
	--lean .lake/build/bin/soroban-vm
lake build +SorobanLean.Host.Sha256Vectors +SorobanLean.Host.Keccak256Vectors
```

The fixture compares the SDK hash wrappers, padding boundaries, multiblock messages, and both orders of hash composition. The SDK model returns a 32-byte value. The host uses legacy Keccak padding with suffix `0x01`. SHA-256 also supplies the hash implementation used in the PRNG model.

## Compare signature operations and Poseidon permutations

```sh
lake build soroban-vm
cargo build --locked --manifest-path tools/host-oracle/Cargo.toml
oracle=tools/host-oracle/target/debug/soroban-host-oracle
lean_runner=.lake/build/bin/soroban-vm
wat2wasm --enable-annotations examples/signature-abi/contract.wat -o /tmp/signature-abi.wasm
wat2wasm --enable-annotations examples/poseidon-abi/contract.wat -o /tmp/poseidon-abi.wasm
python3 scripts/test_signature_abi.py --wasm /tmp/signature-abi.wasm --oracle "$oracle" --lean "$lean_runner"
python3 scripts/test_poseidon_abi.py --wasm /tmp/poseidon-abi.wasm --oracle "$oracle" --lean "$lean_runner"
```

The signature models cover strict Ed25519 verification, low-S secp256r1 verification, and secp256k1 public-key recovery. The fixtures exercise known signatures, SHA-512 padding boundaries, malformed inputs, and both recovery IDs that use the second candidate x-coordinate. SDK models give fixed-width signatures and public keys their decoded types. The Poseidon fixtures compare both BN254 and BLS12-381 permutations over full and partial rounds, including all supported Poseidon2 widths. Proofs cover modeled results, traps, and guest state effects. Production resource charges and correspondence to Stellar's Rust cryptography dependencies remain open.

## Compare curve operations and ML-DSA verification

```sh
lake build soroban-vm
cargo build --locked --manifest-path tools/host-oracle/Cargo.toml
oracle=tools/host-oracle/target/debug/soroban-host-oracle
lean_runner=.lake/build/bin/soroban-vm
wat2wasm --enable-annotations examples/bls12-381/contract.wat -o /tmp/bls12-381.wasm
wat2wasm --enable-annotations examples/bn254-abi/contract.wat -o /tmp/bn254.wasm
wat2wasm --enable-annotations examples/mldsa-abi/contract.wat -o /tmp/mldsa.wasm
python3 scripts/test_bls12_381.py --wasm /tmp/bls12-381.wasm --oracle "$oracle" --lean "$lean_runner"
python3 scripts/test_bn254_abi.py --wasm /tmp/bn254.wasm --oracle "$oracle" --lean "$lean_runner"
python3 scripts/test_mldsa_abi.py --wasm /tmp/mldsa.wasm --oracle "$oracle" --lean "$lean_runner"
```

The curve models cover point decoding and validation, subgroup checks where exposed, arithmetic, mapping and hashing where exposed, and the two multi-pairing checks. The fixtures exercise malformed encodings and nontrivial pairings, including cancellation and bilinearity. The ML-DSA model covers pure external verification for ML-DSA-44, ML-DSA-65, and ML-DSA-87. The fixture uses public NIST ACVP verification vectors. Supply the pinned host's ACVP internal projection through `--acvp` to rerun all 45 pure external vectors. Resource charges and general correspondence to the native cryptography libraries remain open.

## Compare contract and asset IDs

```sh
(cd examples/contract-ids && stellar contract build --locked)
python3 scripts/test_contract_ids.py \
	--wasm examples/contract-ids/target/wasm32v1-none/release/contract_ids.wasm \
	--oracle tools/host-oracle/target/debug/soroban-host-oracle \
	--lean .lake/build/bin/soroban-vm
```

`SorobanLean.Host.ContractId` encodes the network-specific XDR preimages for account and contract deployers and for all three Stellar asset variants. The proof library checks canonical asset encoding and decoding and that the derived ID preserves all 32 SHA-256 digest bytes. The fixture supplies four networks through `--ledger-context` and compares IDs and malformed asset inputs with the pinned host. Deployment, ledger writes, and production resource charges are separate from address derivation.

## Compare executable tags and address lookup

```sh
wat2wasm --enable-annotations examples/executables/contract.wat -o executable-fixture.wasm
python3 scripts/test_executables.py \
	--wasm executable-fixture.wasm \
	--oracle tools/host-oracle/target/debug/soroban-host-oracle \
	--lean .lake/build/bin/soroban-vm
```

The fixture compares executable tags as guest values and XDR, and address lookup for Wasm contracts, accounts, Stellar Asset contracts, and missing addresses. It seeds an external reference with a distinct Wasm hash and checks that updating the owner's persistent tag changes both the storage read and the referenced executable. An explicit executable-tag key must use persistent storage, store an existing 32-byte Wasm hash, and survive delete attempts. Use `executable-tag:<hex bytes>` for typed values. Ledger restoration and production metering are still open.

## Check a vault proof composed with a token specification

```sh
lake build
lake env lean examples/cross-contract-transfer/Proof.lean
```

The example verifies the balance and share effects of a one-to-one vault linked to a token that implements exact transfers. A successful deposit moves the requested amount from the owner to the vault and credits the owner's shares. A successful withdrawal moves the amount back and debits those shares. Unrelated balances are preserved. If the token call succeeds and the vault then rejects the deposit because it exceeds the cap, the modeled transaction rolls back both contracts' changes.

The example treats exact token transfers, the host authorization decision, and the transaction boundary as explicit dependencies. A deployment proof would establish those dependencies for the exact vault and token Wasm hashes, or the native Stellar Asset Contract implementation at the pinned protocol, and connect their composed execution to the host. The example uses unbounded accounting values and does not model production metering.

## Run linked Wasm contracts

```sh
lake build soroban-vm
wat2wasm --enable-annotations examples/wasm-linked-contracts/caller.wat -o /tmp/linked-caller.wasm
wat2wasm --enable-annotations examples/wasm-linked-contracts/callee.wat -o /tmp/linked-callee.wasm
python3 scripts/test_linked_contracts.py \
  --caller /tmp/linked-caller.wasm --callee /tmp/linked-callee.wasm \
  --oracle tools/host-oracle/target/debug/soroban-host-oracle --lean .lake/build/bin/soroban-vm
```

`LinkedLedger` resolves each invocation through its ledger instance and loads the matching validated Wasm bytes from a hash-indexed registry. Nested frames exchange decoded values using separate object tables. The fixture compares direct invoker authorization, event order, isolated persistent storage, rollback of a caught child error, and rollback of both contracts when a parent traps after a successful child call. The `--linked` fixture command registers two Wasm files in a deterministic test ledger.

The runner can register additional linked contracts with repeatable `--dependency <wasm>` options before the invocation steps. These contracts use the aliases `dep2`, `dep3`, and so on. Supply `--seed <hex>` to initialize the base PRNG separately for each top-level invocation.

The invoker-auth adapter decodes `Contract` grant entries from `authorize_as_curr_contract` and matches descendant invocations against their exact arguments or their projected arguments. Entering and leaving a child expires grants scoped to that child, including when its failure is caught. Rollback restores the caller's storage, events, and frame PRNG while retaining advances to the shared base PRNG. Delegated contract-creation grant entries and production resource accounting remain open.

## Compare delegated signer checks

```sh
lake build soroban-vm SorobanLean.Host.SignedAuthVectors
cargo build --locked --manifest-path tools/host-oracle/Cargo.toml
wat2wasm --enable-annotations examples/delegated-auth/root.wat -o /tmp/auth-root.wasm
wat2wasm --enable-annotations examples/delegated-auth/checker.wat -o /tmp/auth-checker.wasm
python3 scripts/test_delegated_auth.py --root /tmp/auth-root.wasm --checker /tmp/auth-checker.wasm \
  --oracle tools/host-oracle/target/debug/soroban-host-oracle --lean .lake/build/bin/soroban-vm
```

`LinkedLedger.runCheckAuth` takes decoded authentication inputs and runs the account's Wasm `__check_auth` export. Delegated custom checks inherit the payload and context and share tracker exhaustion. The classic callback checks Ed25519 signatures and the account's medium threshold against the current classic ledger. The fixture compares nested signer checks, consumption, reentry, and classic signatures with the pinned host.

`AuthPayload` models the legacy and address-bound XDR signing payloads, and `AuthNonce` models expiration and temporary nonce storage. [Signed authorization vectors](../tools/signed-auth-vectors/README.md) compare both payload domains with the pinned Stellar XDR definitions. The differential test covers nonce rollback and replay on the native host. The typed signed runner starts from decoded credentials and resolves their authorization trees through ordinary `require_auth`, native SAC calls, and contract creation. The Lean fixture checks real linked Wasm and nonce rollback, retry, and replay across those call paths.

```sh
wat2wasm --enable-annotations examples/lifecycle/driver.wat -o /tmp/creation-driver.wasm
wat2wasm --enable-annotations examples/lifecycle/initialized.wat -o /tmp/constructor.wasm
lake env lean --run SorobanLean/Host/SignedAuthorizationChecks.lean \
  /tmp/auth-root.wasm /tmp/auth-checker.wasm /tmp/creation-driver.wasm /tmp/constructor.wasm
```

Transaction XDR admission, ledger restoration, and production correspondence remain open.

## Compare upload and deployment

```sh
lake build soroban-vm
cargo build --locked --manifest-path tools/host-oracle/Cargo.toml
fixture_dir=$(mktemp -d)
for name in driver plain initialized nonvoid legacy; do
  wat2wasm --enable-annotations "examples/lifecycle/$name.wat" -o "$fixture_dir/$name.wasm"
done
python3 scripts/test_lifecycle.py \
  --driver "$fixture_dir/driver.wasm" --plain "$fixture_dir/plain.wasm" \
  --initialized "$fixture_dir/initialized.wasm" --nonvoid "$fixture_dir/nonvoid.wasm" \
  --legacy "$fixture_dir/legacy.wasm" \
  --oracle tools/host-oracle/target/debug/soroban-host-oracle --lean .lake/build/bin/soroban-vm
```

`LinkedLedger.runHostFunction` accepts decoded upload, create, create-v2, and invoke operations. A successful upload stores the Wasm bytes under their SHA-256 hash. Creation derives the address, stages the instance, then runs the constructor or native asset initializer before committing. The fixture compares successful deployment, constructor arguments, source-account and direct invoker authorization, executable references, legacy constructor handling, and rollback of storage and events. It retries a deployment with the same salt after a failed invocation.

Upload validates imports through the modeled linker. The byte-and-TTL projection omits the stored code cost extension and production charges. Creation authorization uses modeled source-account grants and the immediate contract invoker. Guest decoding of delegated contract-creation grants and production correspondence remain open.

## Check scalar fields, executable upgrades, and nested frame behavior

```sh
lake build soroban-vm
cargo build --locked --manifest-path tools/host-oracle/Cargo.toml
oracle=tools/host-oracle/target/debug/soroban-host-oracle
lean_runner=.lake/build/bin/soroban-vm

wat2wasm --enable-annotations examples/scalar-fields/contract.wat -o /tmp/scalar-fields.wasm
python3 scripts/test_scalar_fields.py --wasm /tmp/scalar-fields.wasm --oracle "$oracle" --lean "$lean_runner"

wat2wasm --enable-annotations examples/executable-upgrades/current.wat -o /tmp/upgrade-current.wasm
wat2wasm --enable-annotations examples/executable-upgrades/replacement.wat -o /tmp/upgrade-next.wasm
python3 scripts/test_executable_upgrades.py --current /tmp/upgrade-current.wasm \
  --replacement /tmp/upgrade-next.wasm --oracle "$oracle" --lean "$lean_runner"

wat2wasm --enable-annotations examples/invoker-auth/root.wat -o /tmp/invoker-root.wasm
wat2wasm --enable-annotations examples/invoker-auth/worker.wat -o /tmp/invoker-worker.wasm
python3 scripts/test_invoker_auth.py --root /tmp/invoker-root.wasm --worker /tmp/invoker-worker.wasm \
  --oracle "$oracle" --lean "$lean_runner"

wat2wasm --enable-annotations examples/linked-prng/contract.wat -o /tmp/linked-prng.wasm
python3 scripts/test_linked_prng.py --wasm /tmp/linked-prng.wasm --oracle "$oracle" --lean "$lean_runner"
```

The scalar-field model reduces U256 inputs modulo the BLS12-381 or BN254 scalar modulus. Its theorems cover modular arithmetic, exponentiation, inverse correctness on success, and rejection of zero residues. The inverse success theorem assumes coprimality. The executable-upgrade fixture checks typed system events, storage preservation, rollback, and dispatch through a reference whose target changes between calls.

## Check Wasm calls to a native Stellar Asset Contract

```sh
lake build soroban-vm
cargo build --locked --manifest-path tools/host-oracle/Cargo.toml
wat2wasm --enable-annotations examples/linked-sac/caller.wat -o /tmp/linked-sac.wasm
python3 scripts/test_linked_sac.py --wasm /tmp/linked-sac.wasm \
  --oracle tools/host-oracle/target/debug/soroban-host-oracle --lean .lake/build/bin/soroban-vm
```

The linked runner recognizes the built-in executable and dispatches all 18 SAC handlers in the Lean model. Classic-ledger state tracks the account and trustline fields these operations use. The 75-case Protocol 30 comparison checks authorization, reserve limits, account creation, muxed recipients, the burn event for a transfer to the issuer, and rollback across classic and contract state.

```sh
wat2wasm --enable-annotations examples/linked-sac-extended/caller.wat -o /tmp/linked-sac-extended.wasm
python3 scripts/test_linked_sac_extended.py --wasm /tmp/linked-sac-extended.wasm \
  --oracle tools/host-oracle/target/debug/soroban-host-oracle --lean .lake/build/bin/soroban-vm
```

The extended fixture checks allowances, delegated transfers and burns, minting, clawback, admin changes, and trustline creation in 93 additional cases. Allowance theorems cover inclusive expiration, exact deductions, and physical TTL preservation. The model reports an arithmetic trap for an out-of-range trustline reserve sum. The pinned Rust implementation uses I64 addition at that boundary.

```sh
python3 scripts/prove_wasm.py --wasm /tmp/linked-sac.wasm \
  --output .soroban-lean/native-sac --name NativeSac \
  --proof examples/linked-sac/WasmProof.lean --theorem NativeSac.xlm_trace
```

Lean checks the exact Wasm caller built with WABT 1.0.41 and a concrete XLM sequence. The initial classic balances are 1,000 and 200 stroops. A payment of 30 to the contract and a payout of 7 yield 970 and 207 for the accounts and 23 for the contract. An enclosing rejection after a further payment leaves those balances unchanged and discards the transfer event. The proof uses the native SAC model, with the starting ledger and credentials fixed by the example. Production correspondence remains open.

## Extract Rust code to Lean

Unpack the [nightly-2026.11.12-0d21a9e release](https://github.com/AeneasVerif/aeneas/releases/tag/nightly-2026.11.12-0d21a9e) for your platform. Set `AENEAS_HOME` to the directory containing `charon`, `aeneas`, and `backends/lean`. Install the pinned Charon toolchain and add the Wasm target to the Rust toolchain that Stellar CLI uses.

```sh
rustup toolchain install nightly-2026-09-17 --profile minimal -c rustc-dev -c llvm-tools -c rust-src
rustup toolchain install 1.95.0 --profile minimal --target wasm32v1-none
lake build soroban-vm
```

Build and audit the `checked-credit` example with Stellar CLI 28.0.0 and Rust 1.95.0.

```sh
python3 scripts/extract.py \
	--manifest examples/checked-credit/Cargo.toml \
	--output .soroban-lean/credit \
	--name CreditProof \
	--root checked_credit::credit_amount \
	--cargo-arg=--locked \
	--aeneas-home "$AENEAS_HOME" \
	--bridge examples/checked-credit/Bridge.lean \
	--theorem CreditProof.Bridge.credit_amount_matches_host \
	--build-wasm --wasm-toolchain 1.95.0 \
	--wasm-inspector .lake/build/bin/soroban-vm \
	--wasm-proof examples/checked-credit/WasmProof.lean \
	--wasm-theorem CreditProof.WasmProof.credit_correct \
	--wasm-bridge examples/checked-credit/WasmBridge.lean \
	--wasm-bridge-theorem CreditProof.WasmBridge.credit_amount_matches_wasm \
	--check
```

`--build-wasm` runs a locked Stellar CLI release build with the contract's default features. It stores the emitted bytes as `contract.wasm` and records their SHA-256, the build command, and tool versions in `extraction.json`. Use `--wasm-toolchain` to select a Rust toolchain for that build. For an existing artifact, use `--wasm` to supply its bytes.

The bridge theorem relates the extracted `credit_amount` to the exact Wasm export for every U64 input pair. Successful calls return the same 64-bit value. The extracted integer-overflow result corresponds to an `unreachable` trap in the Lean VM. The `wasm_bridge_proof` entry in `extraction.json` records the checked theorem, the translated Rust root, and the embedded artifact definition. Production correspondence to Stellar Core remains a separate proof obligation.

Run extraction on a checkout you trust or in an isolated worker. Charon produces LLBC and Aeneas generates Lean. The output package imports the generated code and `SorobanLean`. Supply `--external-models` when Aeneas emits templates for foreign definitions.

## Prove the pinned Rust ledger deadlines

Use the Rust toolchain specified by the Charon and Aeneas release. Point `--host` at an `rs-soroban-env` checkout that contains the Protocol 30 commit recorded in the inventory.

```sh
python3 scripts/test_native_ledger_ttl.py \
	--host /path/to/rs-soroban-env \
	--output .soroban-lean/native-ledger-ttl \
	--charon /path/to/release/charon \
	--aeneas /path/to/release/aeneas \
	--aeneas-library /path/to/release/backends/lean
```

The script archives the pinned source, checks the hash of `ledger_info.rs`, and adds forwarding entry points in the temporary copy so Charon can reach both inherent methods. Lean proves agreement between the translated minimum and maximum deadlines and `LedgerContext.checkedLiveUntilLedger` for every `u32` sequence and TTL, including both minimum durability variants. The report records both native method proofs and their source provenance. Guest ABI, metering, and deployed execution still require separate correspondence proofs.

## Check metered ledger imports

```sh
python3 scripts/test_native_metered_ledger.py \
  --host /path/to/rs-soroban-env \
  --output .soroban-lean/native-metered-ledger \
  --charon /path/to/release/charon \
  --aeneas /path/to/release/aeneas \
  --aeneas-library /path/to/release/backends/lean
```

The checker links the pinned getters for protocol version, ledger sequence, and maximum live-until ledger to the Lean import dispatcher. The specialization starts at an admitted protocol with tracing disabled and uses the Lean resource meter. It returns the native getter's wire result after the modeled settlement, dispatch charge, and refill. The generic dispatcher also distinguishes validation and marshaling traps, which stop before refill, from returned host errors, which go through refill.

Run `scripts/test_native_dispatch_control.py` with the same options and a fresh output directory to audit the extracted dispatcher for `x/2`, `x/3`, and `x/8`. The checker specializes the pinned Rust macro to those three nullary U32 imports with tracing disabled. Lean proves that the translated wrappers and `ImportDispatch.run` agree on the return word or trap and the projected caller state, including when a refill failure replaces a pending return or host error. Shared `Host` writeback and diagnostic effects remain modeled interfaces. `scripts/extract_native_dispatch.py` still produces the raw, unproved wrapper extraction.

Run `scripts/test_native_dispatch_charge.py` with the native budget checker's
arguments to check the dispatcher's charge forwarding and Wasmi error payload.
It defaults to Protocol 30 and accepts `--protocol 28` for Host 28.0.2.
The checker reads the charge kind and iteration count from the reviewed
Charon LLBC and checks the absent input. Lean proves the returned trap,
updated meter, and unchanged cost schedule for an exclusively borrowable
cell, and checks that borrow contention skips the charge. The report records
the release-specific Wasmi Core lock entry alongside the Host source hashes.
The interpretation assumes live Rc referents, the checked RefCell
normal-return projection, and the Wasmi host-error box payload.

## Check native storage presence and the instance value read

Run `scripts/test_native_storage_has.py` with the Host checkout and tool
paths below. It checks the typed `l/0` ABI from the pinned Host with either
`--protocol 28` or the default Protocol 30. The extracted route derives
durable key construction, enforcement order, native Bool packing, and
instance lookup control. It also checks the typed `l/1` ABI and extracts
the instance arm of that import. Both instance operations use the same
projected map lookup. Lean proves that `get` returns the selected Val,
propagates the lookup error, or reports `Storage/MissingValue` for an
absent entry. Footprint and entry lookups, XDR conversion, diagnostics,
and borrow effects enter through the documented projections.

The checker also extracts the top-frame accessor with a projected
context-stack `RefCell`. Lean relates its return to the modeled stack
effect. A blocked borrow or empty stack reports `Context/InternalError`
without calling the callback. With a live top frame, the effect writes
the callback's updated context back to that frame and preserves every
lower frame, including when the callback returns a Host error. The
projection represents RefCell and slice operations explicitly and uses
an early return for the empty stack so Aeneas can translate the body.
Host field access, nested borrow effects, and diagnostics remain
projected.

On Protocol 28 the checker also extracts release-mode allocation of the
durable ledger key. It checks the LLBC bodies for the allocation guard,
reads the cost discriminant, count and declared size, and generates the
Lean parameters for the `MemAlloc` checkpoint before storage lookup.
The existing budget checker supplies the shared charge semantics. The
Protocol 28 storage package scopes its generated projections so the
same Lean file can import it and the native budget package.

The Protocol 28 checker also audits `MeteredOrdMap::get` and `find` for the
durable footprint and ledger tables. Charon resolves their declared entry
sizes to 25 and 68 bytes. The search copy input is the declared size times
one plus the bit length of the live table length. A hit charges a copy of
one entry before reading it. The checker audits the native binary search
loop and the map's comparison wrapper. The Lean model computes the visited
indices from the table length, passes the meter between comparisons, and
returns immediately on a comparison error.

For a ContractData lookup under a contract ID, the checker also audits the
ledger-key guard, variant dispatch, tuple comparison and fixed-size charge.
The model compares the probe's address and durability using the pinned
XDR declarations. It charges one `MemCmp` with input 48 for the address
and reaches `MemCmp` with input 4 for durability only once the address and
ScVal compare equal. A different supported ledger-key variant returns its
ordering without a comparison charge. A rejected probe or failed charge
returns immediately.

For ScVals representable as `RuntimeVal`, the recursive model derives
the native comparison's depth checks, scalar and byte inputs, and
container copy charges. Vectors charge 96 times the shorter length
and maps charge 192 times the shorter entry count before comparing
children. A map entry compares its key before its value. Lean proves
that a successful comparison agrees with the shared value order and
that a rejected charge or element stops subsequent comparisons.
The model interprets the audited Charon bodies and the pinned depth
implementation, assuming successful budget borrows. XDR decoding is
the projection of already constructed ScVals. ScVal forms outside
`RuntimeVal`, such as nonce keys and absent containers, still use a
projected comparator.

The Protocol 28 checker also extracts both production enforcing-map
constructors. The Lean model builds the footprint in RW-then-RO order and
associates lazy entry bytes and TTLs in RO-then-RW order. It models the
access and search charges, row insertion or replacement, and the vector
clone and strict-order scan after each insertion. It preserves empty
slots through successful admission and checks the present-row TTL before
insertion. The constructor proof uses the audited Charon bodies. The
pinned Aeneas translator rejects the constructors' nested-loop returns.
Key cloning and comparisons outside the supported ContractData path
remain projected. The outer invocation's resource decoding, minimum TTL
guard and initial snapshot clone are separate.

The same insertion model is used for enforcing-mode writes and reached
TTL applications. A write checks the footprint before the lazy-entry
allocation. A delete inserts an absent slot. The map is replaced only
after a successful insertion, and a failure retains the old rows and
the meter returned by the failing operation. The TTL application leaves
both untouched when the proposed TTL cannot increase the old one.

The legacy durable TTL path starts after key construction. It reads
the footprint and lazy ledger row, then derives the deadline from the
ledger sequence, the network TTL limit and the request. The checker
audits the pinned Charon bodies for preparation, extension and network
deadline arithmetic. Lean proves the invalid-threshold and expired-row
error order, checked overflow before the threshold test, and that
clamping passes the original lazy payload to insertion. The model
assumes a successful storage and ledger-info borrow and reports the
error before diagnostic decoration.

## Prove the pinned Rust budget calculations

```sh
python3 scripts/test_native_budget.py \
	--host /path/to/rs-soroban-env \
	--output .soroban-lean/native-budget \
	--charon /path/to/release/charon \
	--aeneas /path/to/release/aeneas \
	--aeneas-library /path/to/release/backends/lean
```

The checker defaults to Protocol 30. Pass `--protocol 28` to check the Host
`28.0.2` source revision `5061e9c40ce6fc74ade9b9b3b49465b0cf7fdccb`. The same
proof infers the native table width from the generated Rust types and
projects all 86 Protocol 28 or 95 Protocol 30 cost types onto the shared
meter. The report records the selected revision, the pinned source hashes,
and the Lean models for external Rust definitions.

Lean checks the translated cost evaluator, fixed-point helpers, remaining
budget, and refunds. The dimension charge proof covers normal and shadow
mode. Usage at or below the selected limit succeeds and usage above it
returns `Budget/ExceededLimit`. The fuel query agrees with
`BudgetFuel.availableWasmiFuel` under the CPU limit, net usage, and fuel-rate
projection.

The `BudgetImpl::charge` proof starts with the budget already mutably borrowed. A CPU limit error returns after recording CPU usage and before charging memory. A memory limit error retains both charges. In normal mode, invalid input shape retains the meter count and iteration updates. Shadow charges update shadow usage counters. Well-shaped normal charges agree with the Lean CPU and memory budget transition. The extraction audit records the two generated call sites that use mutable Option and Result models for tracker writeback.

The extracted `Budget::bulk_charge` returns `Context/InternalError` on borrow contention and otherwise returns the inner charge result. Its Aeneas translation projects away shared-cell updates and guard destruction. A separate model of one live `RefCell` exposes the borrow counter and publishes the proved inner budget state when the guard releases, including when a charge returns an error.

`bulk_charge_meter_projection` combines the extracted return, the modeled
guard writeback, and the complete meter projection for an exclusively
borrowable cell. The projection preserves the resolved cost schedule on
success and failure. Native pointer, guard, and shared-cell effects retain
the scope of the modeled lifecycle and the separate checks below.

## Check the pinned RefCell borrow and drop paths

```sh
python3 scripts/test_native_refcell_effects.py \
	--host /path/to/rs-soroban-env \
	--output .soroban-lean/native-refcell-effects \
	--charon /path/to/release/charon \
	--aeneas /path/to/release/aeneas \
	--aeneas-library /path/to/release/backends/lean
```

Pass `--protocol 28` for the same Host 28.0.2 reference as the native budget
checker. The checker uses a separate Cargo target for the precise-drop
extraction because it needs a different sysroot.

The checker also requires the pinned Rust toolchain's `rust-src` component. Charon extracts the exact host call, standard-library acquisition, mutable dereference, and guard destruction. The checker verifies their reviewed LLBC bodies and reads the counter operations from the extraction. Lean checks that the interpreted payload has the exact proved charge state while the guard still holds the borrow and that destruction restores the idle counter. The interpretation uses the Rust pointer and `UnsafeCell` projection laws for a live `Rc` referent on normal return paths. The report includes the direct Aeneas diagnostic for these standard-library bodies.

## Check shared Host state across dispatch

```sh
python3 scripts/test_native_dispatch_rc.py \
  --host /path/to/rs-soroban-env \
  --engine /path/to/soroban-wasmi-0.31.1-soroban.29.0.0.crate \
  --output .soroban-lean/native-dispatch-rc \
  --charon /path/to/release/charon \
  --aeneas /path/to/release/aeneas
```

The checker audits the pinned `Caller::data`, `Store::data`, derived Host and Budget clones, field accesses, and ordinary `Rc` drop. For a live allocation whose strong count can be incremented, Lean checks that the dispatch clone refers to the same Host, ledger cell, and budget allocation. Dropping the temporary Host restores the original count and preserves writes to both fields. A native Wasmi callback exercises the sharing through an actual `Caller<Host>` and observes the ledger and budget changes through the store.

The report records the pinned Rust source, reviewed Charon LLBC, Lean theorems, and native observation. The Lean interpretation assumes Rust pointer and field projection laws and successful field effects. Direct Aeneas translation encounters an unsupported `NonNull` type. The audit covers nonfinal drops and dispatch's borrowed budget handle, along with the separate `budget_cloned` helper.

## Prove the pinned Wasmi fuel refill

```sh
python3 scripts/test_native_wasmi_fuel.py \
	--host /path/to/rs-soroban-env \
	--crate /path/to/soroban-wasmi-0.31.1-soroban.29.0.0.crate \
	--output .soroban-lean/native-wasmi-fuel \
	--charon /path/to/release/charon \
	--aeneas /path/to/release/aeneas \
	--aeneas-library /path/to/release/backends/lean
```

The checker extracts the budget method and Wasmi's fuel, store, and caller methods. Lean proves that refilling a clean, metered store with the amount from the native budget sets both fuel counters and preserves the rest of the projected store. Other theorems cover disabled metering, reset, and counter overflow. The settlement and refill checker below covers Soroban's cleanliness check and budget borrow.

## Prove the pinned Soroban fuel settlement and refill

```sh
python3 scripts/test_native_fuel_settlement.py \
	--host /path/to/rs-soroban-env \
	--crate /path/to/soroban-wasmi-0.31.1-soroban.29.0.0.crate \
	--output .soroban-lean/native-fuel-settlement \
	--charon /path/to/release/charon \
	--aeneas /path/to/release/aeneas \
	--aeneas-library /path/to/release/backends/lean
```

The checker extracts Soroban's `return_fuel_to_host` and links it to the extracted Wasmi store methods. Lean proves that settlement reads consumed fuel, charges `WasmInsnExec` with that count and no input, and resets fuel after a successful charge. The linked theorem follows the extracted `BudgetImpl::charge` and retains its CPU, memory, and tracker updates, including writes made before a returned budget error. The Wasmi error adapter and the projected host error code are explicit in the proof.

The checked RefCell receipt links settlement to the extracted outer charge result and the reviewed LLBC cell effects. Borrow contention returns the host borrow error before the inner charge or fuel reset. A charge rejection returns the original store with the charged budget payload and the borrow counter restored to idle. Successful settlement resets only the store's fuel counters. The report links the pinned RefCell proof and its live-referent assumptions.

The same checker links Soroban's extracted `add_fuel_to_vm` and `is_clean` methods to Wasmi's extracted caller methods and the host's budget query. It checks both counters, the dirty-store error, disabled metering, and the borrow error on a clean caller with a contended budget. On success, it proves that the caller receives the Lean model's remaining fuel and the reviewed RefCell read restores the budget cell. The Wasmi error adapter, diagnostic side effects, and the dispatcher's `VmCaller` lookup are explicit boundaries.

## Prove the pinned Rust value ABI

```sh
python3 scripts/test_native_value_abi.py \
	--host /path/to/rs-soroban-env \
	--output .soroban-lean/native-value-abi \
	--charon /path/to/release/charon \
	--aeneas /path/to/release/aeneas \
	--aeneas-library /path/to/release/backends/lean
```

Charon and Aeneas translate the original `soroban-env-common` methods behind the forwarding entry points. The script qualifies Lean's `Bool` in generated signatures because the translated Soroban wrapper also uses the name `Bool`. Lean checks U32, I32, Bool, and Void encodings, plus the tag, body, and field operations on arbitrary 64-bit words. Lean proves that the extracted `Val::is_good` check agrees with the structural model for every 64-bit ABI word. This includes reserved bits, tag ranges, small symbol bounds, and the Rust conversion to XDR errors. Contract errors accept any 32-bit code. Other recognized error kinds accept codes 0 through 9. The proof models the guarded Rust enum cast explicitly. It also checks that the extracted `EnvBase` default validates structure before calling object validation and passes `Value/InvalidInput` into the environment's error conversion. Aeneas cannot translate the mutually recursive object conversion trait group, so this proof supplies a source-pinned Lean implementation of `Object::try_from`. Host object lookup and error promotion are explicit callbacks. The report records the checked theorems and source hashes. The checker also extracts the two native handle readers. Lean proves that the reference generated by `GuestObjects.reference` decodes to the same table index for indexes below `2^31`. Handle-table lookup and the host call boundary require separate proofs.

## Prove the pinned Wasmi integer kernels

```sh
python3 scripts/test_native_wasmi_integer.py \
  --host /path/to/rs-soroban-env --crate /path/to/wasmi_core-0.13.0.crate \
  --output .soroban-lean/native-wasmi --charon /path/to/release/charon \
  --aeneas /path/to/release/aeneas --aeneas-library /path/to/release/backends/lean
```

The script verifies the Wasmi engine and kernel checksums in the pinned host lockfile. Lean proves agreement with `Wasm.Integer.evalBin` for all 15 i32 and i64 binary operators, including integer division traps, signed and unsigned shifts, and rotations. For bitwise operations and shifts, the script specializes the callbacks from the pinned `UntypedValue` methods to primitive Rust operands. The extracted rotation methods come from the pinned `Integer` trait implementations. The four Rust wrapping-remainder primitives use explicit definitions built from Aeneas's bitvector remainder operations.

The kernel checker also extracts the equality, signed and unsigned comparison, and `eqz` callbacks at both widths. Lean relates their native boolean stack words to the 32-bit Wasm result.

## Prove Wasmi integer lowering and dispatch

```sh
python3 scripts/test_native_wasmi_dispatch.py \
	--host /path/to/rs-soroban-env \
	--engine /path/to/soroban-wasmi-0.31.1-soroban.29.0.0.crate \
	--crate /path/to/wasmi_core-0.13.0.crate \
	--output .soroban-lean/native-wasmi-dispatch \
	--charon /path/to/release/charon \
	--aeneas /path/to/release/aeneas \
	--aeneas-library /path/to/release/backends/lean
```

The checker verifies the Wasmi archive and the source excerpts used by the lowering and dispatch models. Lean relates admitted straight-line bodies with an empty entry stack and one root result. The proof covers mixed-width integer operations and all i64 literals, including values that Wasmi allocates in the engine's constant pool. Pool indices remain valid after later allocations. The Rust map, vector, locks, and raw cursor enter as source-audited models. Wasm control flow, fuel charging, and Soroban host dispatch remain separate correspondence obligations.

For comparisons, the checker audits the pinned Wasmi translator and visitor paths. Lean checks the stack update and i32 result for one comparison instruction, including when the operands are i64. This proof starts at the matched decoded instruction with the operands already on the stack.

## Check compiled artifacts

### Check a proof of compiled Wasm

```sh
wat2wasm --enable-annotations examples/wasm-inline-credit/contract.wat -o inline-credit.wasm
python3 scripts/prove_wasm.py \
	--wasm inline-credit.wasm \
	--output .soroban-lean/credit-wasm \
	--name SmallCredit \
	--proof examples/wasm-inline-credit/WasmProof.lean \
	--theorem SmallCredit.credit
```

The command embeds the exact Wasm bytes in the Lean package and builds the requested theorem. The theorem uses `Artifact.Satisfies`, which ties its property to the decoded module after validation and the Soroban interface check. The example proves that the compiled `credit` export returns 42 for inputs 19 and 23 within 30 VM steps.

The report records the Wasm and proof hashes and lists theorems after Lean has checked them. For a combined source and Wasm build, pass `--wasm-proof` and `--wasm-theorem` to `scripts/extract.py` with `--wasm` and `--check`. The artifact theorem describes execution in the Lean VM model. Production correspondence to Stellar Core remains a separate proof obligation.

### Check the compiled SDK credit example

Build `examples/checked-credit` with `stellar contract build --locked`. The example was checked with Stellar CLI 28.0.0 and Rust 1.95.0. Pass the emitted `checked_credit.wasm` to the proof script.

```sh
python3 scripts/prove_wasm.py \
	--wasm examples/checked-credit/target/wasm32v1-none/release/checked_credit.wasm \
	--output .soroban-lean/compiled-credit --name CreditProof \
	--proof examples/checked-credit/WasmProof.lean \
	--theorem CreditProof.WasmProof.credit_correct
```

Lean proves the result for every pair of U64 inputs on the exact SDK-built bytes. The proof covers inline and object-backed inputs and results, including the overflow trap. The ten-case theorem `CreditProof.WasmProof.credit_cases` checks the same inputs as the differential test against the pinned host. The artifact proof describes the Lean VM and U64 host adapter.

### Check a linked vault and token

```sh
wat2wasm --enable-annotations examples/wasm-token-vault/vault.wat -o vault.wasm
wat2wasm --enable-annotations examples/wasm-token-vault/token.wat -o token.wasm
python3 scripts/prove_wasm.py \
  --wasm vault.wasm --linked-wasm Token=token.wasm \
  --output .soroban-lean/token-vault --name TokenVault \
  --proof examples/wasm-token-vault/WasmProof.lean \
  --theorem TokenVault.deposit_and_withdraw
```

The proof runs a concrete sequence from an initialized ledger. It checks the owner's balance, the vault's balance, and the owner's shares after an authorized deposit, a deposit missing its child authorization, an abort after a successful transfer, and a withdrawal authorized by the vault as the token's direct invoker. The fixture accepts an explicit token address and has a setup-only balance setter. The checked example fixes the token address, starting balances, and amounts.

The proof package contains both Wasm binaries and their Lean byte definitions. The audit requires the theorem to name both definitions in CLI order, and the report records each SHA-256 hash and the checked theorem. The example pins the exact bytes produced with WABT 1.0.41. It has Lean model scope.

```sh
lake build soroban-vm
cargo build --locked --manifest-path tools/host-oracle/Cargo.toml
python3 scripts/test_token_vault.py --vault vault.wasm --token token.wasm \
  --oracle tools/host-oracle/target/debug/soroban-host-oracle --lean .lake/build/bin/soroban-vm
```

The 75-step differential fixture replays the theorem's transactions against the pinned Protocol 30 host. It also checks unrelated balances, insufficient funds, mismatched grant arguments, and overflow rejection.

### Check a stateful source proof

```sh
(cd examples/storage-ledger && stellar contract build --locked)
python3 scripts/extract.py \
	--manifest examples/storage-ledger/Cargo.toml \
	--output .soroban-lean/storage-put \
	--name StoragePut \
	--root crate::StorageLedger::put \
	--root crate::StorageLedger::put_then_panic \
	--opaque crate::write \
	--effect-root StorageLedger.put \
	--effect-root StorageLedger.put_then_panic \
	--effect-external write \
	--cargo-arg=--locked \
	--charon /path/to/charon \
	--aeneas /path/to/aeneas \
	--external-models examples/storage-ledger/SourceModels \
	--bridge examples/storage-ledger/SourceBridge.lean \
	--theorem StoragePut.Bridge.put_storage_matches_host \
	--theorem StoragePut.Bridge.put_source_erasure \
	--theorem StoragePut.Bridge.put_failure_rolls_back \
	--theorem StoragePut.Bridge.put_then_panic_rolls_back \
	--wasm examples/storage-ledger/target/wasm32v1-none/release/storage_ledger.wasm \
	--wasm-inspector .lake/build/bin/soroban-vm \
	--check
```

The script finds each selected function in Aeneas's translation manifest and generates a monad-polymorphic copy in `Code/Effects.lean`. It retains Aeneas's generated functions and checks that specializing each copy to Aeneas's result type recovers its original. The source bridge specializes the lifted functions to a computation that carries the ledger state. The external model for the fixture's `write` helper uses the SDK storage model. The theorems cover the returned value, updated slot, TTL, other slots, and rollback when the Rust method panics after a write.

The effect lift supports straight-line Aeneas functions with selected external calls, pure bindings, and a final success or failure. The report records the translation, lifted code, and external model hashes. The proof depends on the selected external model for the Rust helper. Connecting that model to the compiled Wasm and native host requires separate correspondence evidence.
