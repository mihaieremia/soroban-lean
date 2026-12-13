# Persistent SDK records across calls

Use the [ledger guest toolchain](../ledger-reference/README.md) with the guest and host
dependency locks cached. Run from the repository root with a new output directory.

```sh
python3 experiments/stored-map/check.py --out .srbl/stored-map
lake env lean tests/host/StoredMap.lean
```

[Fixture.rs](Fixture.rs) uses SDK 30.0.0 to store a map of named records in persistent
key 7. A successful edit sets a record, reads it back, changes its live flag, replaces
the record and writes the map. The rejection case runs the edit and then returns a
contract error. The [enforcing runner](main.rs) supplies the exact preceding ledger
entry and TTL to each call at ledger sequence 100, with code and instance read-only.
It checks both the error code and absence of committed changes for the rejected call.

The checker compares 12 calls with [the executable model](Observe.lean). It checks
the returned ScVal bytes and five complete stored maps, including an empty map.
Separate negative controls change one stored value and one read after rollback.
Lean evaluates the finite comparison with `#guard`.

The [generic theorems](../../SorobanLean/SDK/StoredMap.lean) cover successful typed
map edits, removals, unrelated cells, persisted readback and invariant preservation
over arbitrary allowed batches. They require a represented map, ordered keys, faithful
codecs and the modeled ledger operations. The fixture supplies an empty default for a
missing cell, with a separate readback proof for edits. An invalid map cannot use that
default. The observed rollout does not prove a universal correspondence between the
Rust contract and its model. Authorization, expiry, outside writes and resource limits
remain outside that comparison.
