# Stellar host oracle

Run the repo's checked-credit fixture against the Protocol 30 Stellar host. Cargo pins the host source to the same revision as the coverage inventory.

```sh
cargo build --locked --manifest-path tools/host-oracle/Cargo.toml
tools/host-oracle/target/debug/soroban-host-oracle --version
tools/host-oracle/target/debug/soroban-host-oracle \
	examples/checked-credit/target/wasm32v1-none/release/checked_credit.wasm \
	credit 19 23
```

The last command prints `{"status":"ok","value":"42"}`. Use decimal u64 values for arguments. The runner creates an in-memory host with a recording footprint and its default budget. It registers the supplied Wasm and invokes the selected export through the host's XDR API.

The runner reports u64 results as decimal strings and invocation failures as XDR error classes and codes. For checked-credit overflow, the pinned host reports `WasmVm` and `InvalidAction`. Registration, IO, and argument failures exit with a nonzero status.

Use `scripts/test_vm.py` to compare checked-credit results with the Lean executable. The comparison covers fixture return values and the overflow trap. It gives evidence for those executions. Network fees, authorization, and metering equivalence require separate checks.

## Observe storage across calls

Use `--sequence` to register the binary once and invoke the same contract for each step. Pass `export:arg1,arg2` for a call with arguments and `export:` for a call without arguments. The runner returns an array of results in step order. A contract error is a result, so later steps can check which writes survived it.

```sh
tools/host-oracle/target/debug/soroban-host-oracle --storage-context
tools/host-oracle/target/debug/soroban-host-oracle --sequence \
	examples/storage-ledger/target/wasm32v1-none/release/storage_ledger.wasm \
	'put:0,44,100' '@ttl:1,44' 'put_then_panic:0,44,999' 'get:0,44'
```

`--storage-context` reports the ledger sequence and inclusive TTL bounds from the pinned host configuration. `@ttl:0,key` reads the inclusive live-until ledger for a temporary key. `@ttl:1,key` reads a persistent key. TTL probes use the native host's test-frame API. An absent key reports `Storage/MissingValue`.

## Exercise source-account authorization

Use `--auth` with an export whose first argument is an address and whose remaining arguments are U64 values. The aliases `source` and `other` represent distinct synthetic accounts. The oracle sets `source` as the authenticated transaction source and installs an enforcing authorization manager.

```sh
tools/host-oracle/target/debug/soroban-host-oracle --auth \
	examples/auth-guard/target/wasm32v1-none/release/auth_guard.wasm \
	check source 'check:source,41' 41
```

Pass `-` for an empty grant list. Pass `function:arg1,arg2` for one source-account grant rooted at the registered contract. Quote multiple grants and separate them with `|`. Grant arguments accept decimal U64 values and the two account aliases. The fixture uses this mode to check exact function and argument matching, argument projection, and consumption of a grant on first use. It exercises the host's source-account authorization logic with synthetic transaction inputs.

## Exercise the 256-bit SDK interface

Use `--int256` to invoke an export with typed arguments. For example, this selects the most significant limb from an `I256` constructed by the SDK.

```sh
tools/host-oracle/target/debug/soroban-host-oracle --int256 \
	examples/int256-abi/target/wasm32v1-none/release/int256_abi.wasm \
	i_parts i64:-2 u64:1 u64:2 u64:3 u64:0
```

Pass decimal strings for `u32`, `u64`, `i64`, `u128`, `i128`, `timepoint`, and `duration`. Pass 64 hex digits for `u256` and `i256`, using big-endian two's-complement bits for signed values. Pass an even number of hex digits for `bytes` and `string`. The output reports lowercase hex, decimal strings, or an empty string for a `void` result such as a checked operation returning `None`. This example prints `{"status":"ok","type":"i64","value":"-2"}`. Invocation errors use the same XDR classes and codes as the other modes.

Use `scripts/test_int256.py` to compare the pinned host and Lean on the compiled fixture. The script verifies that the fixture imports every eligible U256 and I256 host function in the protocol inventory, plus `bytes_get` and `bytes_len`. Its expected results cover representation boundaries, big-endian conversion, limb extraction, arithmetic, and checked operations.

## Combine authorization, arithmetic, and persistent storage

For the typed command, pass vectors as `vec:["u32:7","bytes:ff","vec:[]"]`. Each nested result is a JSON object with `type` and `value`. Use `bool:true`, `bool:false`, and `void:` for those values. Use `symbol:Name_1` for symbols and `map:[["symbol:key","u32:7"]]` for a map with keys in Stellar order.

Use `--ledger` to register one contract and invoke a sequence of typed calls through the enforcing host. Each invocation takes `export@grants@args`. Grant and call arguments accept the same scalar types as `--int256` plus `address:source` and `address:other`. Use `-` for an empty grant list, or join multiple `function=arg1,arg2` grants with `|`. The transaction source is the same synthetic `source` account as in `--auth`. Each invocation installs its own grants.

For `--linked`, an optional grant array between the export and the arguments supplies source-account authorization for that invocation. Each node has `target` (a contract alias), `function`, `args` (typed strings), and `children` (a list of nodes). For example, `withdraw@[{"target":"self","function":"withdraw","args":["address:source","callee","u32:7"],"children":[]}]@address:source,callee,u32:7` authorizes the vault withdrawal in the token fixture. The usual `export@args` form supplies an empty grant array.

After the caller and callee Wasm paths, repeat `--dependency <wasm>` to register contracts with aliases `dep2`, `dep3`, and so on. Pass `--seed <32-byte hex>` to reset the base PRNG before each top-level step. Both options go before the first step.

Use `--linked-sac <caller-wasm> <native|credit|credit-admin|credit-trust> <steps>` to use the native Stellar Asset Contract as the `asset` alias. The `native` mode seeds synthetic XLM accounts. The credit modes use a DEMO asset and make its synthetic issuer available as `issuer`. The `credit-admin` mode authenticates the issuer as the transaction source and seeds revocable, clawback-enabled trustlines. The `credit-trust` mode seeds an expired allowance at ledger 10 and leaves the transaction source's trustline absent. All modes accept the same invocation and grant syntax as `--linked`.

```sh
amount=0000000000000000000000000000000000000000000000010000000000000000
args="address:source,u64:17,u256:$amount"
tools/host-oracle/target/debug/soroban-host-oracle --ledger \
	examples/authorized-ledger/target/wasm32v1-none/release/authorized_ledger.wasm \
	"credit@credit=$args@$args" 'read@-@u64:17'
```

The runner prints an array of typed results in invocation order. A failed invocation rolls back tentative contract writes, so subsequent reads can check that the previous balance was restored. Use `scripts/test_authorized_ledger.py` for the comparison with Lean.

Use `--ledger-context <sequence> <timestamp> <max-entry-ttl> <network-id-hex> <contract-id-hex> <wasm> <export>...` to invoke zero-argument exports at a supplied test ledger. Both IDs use 64 hexadecimal digits. The native runner checks the supplied contract ID against the address that registration returns for the given network. Use `scripts/test_ledger_context.py` to derive that ID and compare the typed results with Lean.

Use `'@ttl@persistent@symbol:KEY'` or `'@ttl@temporary@u128:123'` as a `--ledger` step to report a typed `u32` live-until ledger. The final field takes one complete typed key.

Use `--contract-ttl <wasm> '@ttl' 'instance@u32:4095,u32:5000' '@ttl'` with the contract TTL fixture. Each `@ttl` step reports the inclusive live-until ledger of the registered contract instance and its Wasm code. Invocation steps return the usual typed result.

## Invoke two linked Wasm contracts

Use `--linked <caller-wasm> <callee-wasm> <export>@<args> ...` to register two contracts and run successive invocations against the caller. Each invocation takes comma-delimited typed arguments. The aliases `self` and `callee` pass the two registered contract addresses. Registration uses the synthetic Ed25519 account with a repeated `0x01` public key and salts of 32 zero bytes for the caller and 32 `0x01` bytes for the callee.

The runner returns each typed result and its committed public events. Use `scripts/test_linked_contracts.py` with the compiled WAT modules in `examples/wasm-linked-contracts` to compare contract calls, object transfers, persistent writes, events, rollback, and reentry checks against Lean.
