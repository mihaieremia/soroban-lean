# Check an address transfer with a nested Wasm hook

The [transfer contract](src/lib.rs) requires the sender's authorization.
It debits and credits persistent u64 balances, then invokes a separate
[contract](hook/src/lib.rs) that writes a counter. If the hook rejects the
call, all three writes must disappear. A third balance stays unchanged.

From the root of a [primed checkout](../../docs/tutorials/quickstart.md),
run these commands with Bash, jq and sha256sum available.

```bash
out=$(mktemp -d)/transfer
CARGO_BUILD_JOBS=2 CARGO_PROFILE_TEST_DEBUG=0 LEAN_NUM_THREADS=2 \
  bash scripts/compat/transfer.sh "$out"
jq '{status, correspondence, effects, assumptions, theorem_types}' "$out/proof/report.json"
PYTHONPATH=cli python3 cli/test_transfer.py --proof "$out/proof/binding/proof/TransferProof.lean"
```

The script uses the fee fixture's locked SDK dependencies, builds both
Wasm modules with Stellar CLI, and runs [the test](tests/transfer.rs) on the
SDK test host. It checks that the scanned transfer module matches the tested
bytes. The last command checks the original generated proof and requires
Lean to reject changes to the sender authorization, debit or hook target.

## Interpret the results

- The [binding checker](../../cli/srbl_core/transfer.py) extracts the selected
  Rust method and reinterprets its generated Aeneas definitions using the
  [stateful SDK model](../../SorobanLean/Host/Transfer.lean). This supplies
  a stateful Result and explicit authorization and hook outcomes. The
  checker records the model assumptions and replays the theorems.
- The [host model](../../SorobanLean/Host/TransferFrame.lean) separately
  executes authorized writes and dispatches the hook on the staged ledger.
  Every failure after frame entry restores its savepoint. Success preserves
  the two-account sum and unrelated balances when the hook leaves the
  caller's balance projection unchanged. The counter registry discharges
  that condition for any supplied next count and approval bit. Its
  `counter_total` theorem covers all outcomes for any finite list containing
  the sender and recipient equally often. [Lean witnesses](../host/TransferFrame.lean)
  check TTL preservation and creation, denial, commit and nested rejection.
- [HostBridge](HostBridge.lean) imports the generated method from each run
  and compares its success bit and all committed caller balances with the
  decoded host action. The theorem obtains the authorization and hook
  outcomes from the ledger. It proves successful staging for authorized
  transfers with valid arithmetic given live entries, valid codecs and
  sufficient footprint rights. It requires a hook that preserves the
  caller's balance projection. For the counter registry the latter
  condition is proved. The script compares both elaborated theorem types
  across two fresh builds in the proof and replay directories.
- The Wasm checks exercise SDK 28.0.0 with host 28.0.2. They check absent
  and mismatched authorization, successful transfers, a new recipient,
  self-transfer, insufficient funds and nested rejection with error 19.
  Successful calls use argument-specific mock credentials. No signature
  verification claim follows.

The host frame starts after outer dispatch, with decoded keys and live
storage. Its counter abstraction leaves counter arithmetic and configuration
loading to the fixture. The Rust extraction, decoded host model and compiled
tests provide three distinct kinds of evidence. Equivalence of the Wasm
modules to the host model, VM metering and full SDK correspondence remain
open.
