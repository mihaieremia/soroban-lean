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
jq -e '.packages["strict-registry"].dependency_preflight |
  .status == "passed" and (.sha256 | length == 64)' "$out/run/scan/report.json"
jq -e '
  .status == "incomplete" and .strict.status == "incomplete" and
  (.strict.endpoints | length) == 2 and
  (.strict.endpoints["strict-registry::initialize"].transition |
    .status == "checked_under_model" and .writes == 2 and
    (.statements | keys) == ["RecordProof.Ledger.committed", "RecordProof.Ledger.final_values",
                            "RecordProof.Ledger.rollback",
                            "RecordProof.Ledger.second_failure"]) and
  (.strict.endpoints["strict-registry::read"].transition |
    .status == "checked_under_model" and .writes == 0 and
    .chains == ["strict_registry::Registry::initialize"] and
    (.statements | keys) == ["RecordProof.Ledger.Chain0.after_commit", "RecordProof.Ledger.Chain0.after_failure",
                            "RecordProof.Ledger.Chain0.return_commit", "RecordProof.Ledger.Chain0.return_failure",
                            "RecordProof.Ledger.abi_after_set", "RecordProof.Ledger.abi_invalid",
                            "RecordProof.Ledger.abi_readback", "RecordProof.Ledger.abi_repeated_key", "RecordProof.Ledger.abi_return",
                            "RecordProof.Ledger.read_absent", "RecordProof.Ledger.read_after_edits", "RecordProof.Ledger.read_after_set",
                            "RecordProof.Ledger.read_failure", "RecordProof.Ledger.read_invalid",
                            "RecordProof.Ledger.read_missing_key", "RecordProof.Ledger.read_present",
                            "RecordProof.Ledger.read_selected"]) and
  all(.strict.endpoints[]; .transition.correspondence == "open") and
  all(.strict.endpoints[]; .storage_status == "checked_under_model" and
    (.storage_statements | length) > 0 and (.open | index("production host") != null)) and
  (.strict.packages["strict-registry"] |
     .guest_address.status == "conditional" and
     .guest_address.slots["read::input:0"].dependency == "AddressProof.sdk_address" and
     .guest_address.slots["read::output:0"].status == "open" and
     .native_codec.status == "conditional" and
     .native_codec.slots["initialize::output:0"].dependency == "SDKVal.sdk_unit" and
     .native_codec.slots["read::output:0"].status == "open" and
     .codec_status == "replayed" and .trait_status == "conditional" and
     .registry_status == "indexed" and (.statements | length) > 0 and
     (.statements | has("SrblTypes.F_read.output_0_word_export") and
       has("SrblTypes.F_read.output_0_word_error") and
       has("SrblTypes.T_Position.codec_optional_capacity") and
       has("SrblTypes.T_Position.fields_words_scan") and
       has("SrblTypes.T_Position.fields_words_export")) and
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
