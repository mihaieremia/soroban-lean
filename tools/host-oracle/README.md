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
