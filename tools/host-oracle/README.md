# Stellar host oracle

Run the repo's checked-credit fixture against the Protocol 30 Stellar host. Cargo pins the host source to the same revision as the coverage inventory.

```sh
cargo build --locked --manifest-path tools/host-oracle/Cargo.toml
tools/host-oracle/target/debug/soroban-host-oracle --version
tools/host-oracle/target/debug/soroban-host-oracle \
	examples/checked-credit/target/wasm32v1-none/release/checked_credit.wasm \
	credit 19 23
```

The last command prints `{"status":"ok","value":"42"}`. Use decimal u64 values for arguments. The runner creates a fresh in-memory host with a recording footprint and its default budget for each invocation. It registers the supplied Wasm and invokes the selected export through the host's XDR API.

The runner reports u64 results as decimal strings and invocation failures as XDR error classes and codes. For checked-credit overflow, the pinned host reports `WasmVm` and `InvalidAction`. Registration, IO, and argument failures exit with a nonzero status.

Use `scripts/test_vm.py` to compare checked-credit results with the Lean executable. The comparison covers fixture return values and the overflow trap. It gives evidence for those executions. Network fees, authorization, and metering equivalence require separate checks.
