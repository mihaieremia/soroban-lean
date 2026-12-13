#!/usr/bin/env bash
# A verified model with an open implementation dependency must fail the strict gate.
set -euo pipefail
export CARGO_NET_OFFLINE=true GIT_ALLOW_PROTOCOL=file MATHLIB_NO_CACHE_ON_UPDATE=1
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2} CARGO_BUILD_JOBS=${CARGO_BUILD_JOBS:-2}
unset CARGO_TARGET_DIR PYTHONPATH LEAN_PATH
mkdir "${1:?pass a fresh output directory}"
out=$(cd "$1" && pwd)
cd "$(dirname "$0")/../.."
export SRBL_HOME="$PWD"
mkdir -p "$out/contract/src"
cp experiments/strict/Fixture.rs "$out/contract/src/lib.rs"
cp experiments/strict/Contract.toml "$out/contract/Cargo.toml"
cp experiments/strict/contract.lock "$out/contract/Cargo.lock"
# Pin the cache condition before collecting evidence. Charon may assign
# different declaration IDs when it also builds the dependencies. Retain
# the unscored preflight separately and never choose between extractions.
charon=$(PYTHONPATH=cli python3 -B -c 'from srbl_core.execution import binaries; print(binaries()[0])')
(cd "$out/contract" && "$charon" cargo --preset=aeneas --dest-file "$out/preflight.llbc" \
  -- --locked --package strict-registry --lib) >"$out/preflight.log" 2>&1
expect_incomplete() {
    local rc=0
    python3 -B cli/srbl.py "$@" --json || rc=$?
    if [[ $rc != 3 ]]; then
        echo "Expected incomplete (3), got $rc" >&2
        return 1
    fi
}
expect_incomplete repo --workspace "$out/contract" --spec experiments/strict/invariants.json \
  --jobs 2 --strict --out "$out/run" > "$out/result.json"
jq -e '
  .status == "incomplete" and .strict.status == "incomplete" and
  (.strict.endpoints | length) == 2 and
  all(.strict.endpoints[]; .storage_status == "checked_under_model" and
    (.storage_statements | length) > 0 and (.open | index("production host") != null)) and
  (.strict.packages["strict-registry"] |
     .codec_status == "replayed" and .trait_status == "conditional" and
     .registry_status == "indexed" and (.statements | length) > 0 and
     (.registry | keys) == (.statements | keys))' "$out/result.json"
jq -e '.model_replay.status == "passed" and .status == "open" and
        .storage_composition.status == "checked_under_model" and
        .storage_composition.replay == "passed" and
        (.dependencies["SupplyBinding.initialized_history"].edges | contains(
           ["SupplyBinding.history", "SupplyBinding.initialization"])) and
        (.dependencies["SupplyBinding.edit_history"].imports | contains(["SorobanLean.SDK.SupplyLedger.history"])) and
        (.obligations | length) >= 17 and
        ([.obligations[] | select(.kind=="simulation") | .endpoint] | sort) == (.inventory | sort)' \
  "$out/run/stateful/0/proof/invariant.json"
expect_incomplete replay --evidence "$out/run" --offline --jobs 2 --out "$out/replay" > "$out/comparison.json"
jq -e '.status == "matched" and .verdict == "incomplete"' "$out/comparison.json"
