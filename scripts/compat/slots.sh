#!/usr/bin/env bash
# Check initialization, preservation and refutation on a locked two-slot project.
set -euo pipefail
cd "$(dirname "$0")/../.."
export SRBL_HOME="$PWD" CARGO_NET_OFFLINE=true GIT_ALLOW_PROTOCOL=file
unset CARGO_TARGET_DIR PYTHONPATH
out=${1:?pass a fresh output directory}
mkdir "$out"
out=$(cd "$out" && pwd)
contract="$out/contract"
mkdir -p "$contract/src" "$contract/tests"
for file in Cargo.toml Cargo.lock; do
    sed 's/^name = "fee-split-contract"$/name = "slot-bounds"/' "examples/fee-split/contract/$file" > "$contract/$file"
done
cp tests/workflow/slots.rs "$contract/src/lib.rs"
cp tests/workflow/slots_wasm.rs "$contract/tests/"
cp tests/storage-invariants/slots.json "$out/ordered.json"
jq '.predicate.and[1].le[0].add[1]=11' "$out/ordered.json" > "$out/stronger.json"
verify_slots() {
    "${SRBL_BIN:-srbl}" storage-invariant --workspace "$contract" --spec "$out/$1.json" \
      --out "$out/$1" --json > "$out/$1-result.json"
}
verify_slots ordered
jq -e '.status == "checked_under_model" and .correspondence == "open" and
       .replay == "passed" and (.bindings|length) == 3 and
       all(.bindings[]; .review.status == "matched") and
       (.theorem_types|has("SlotModel.all_reachable"))' "$out/ordered-result.json"
rc=0
verify_slots stronger || rc=$?
test "$rc" = 1
jq -e '.status == "refuted_under_model" and .counterexample.initializer == "__constructor" and
       .replay == "passed" and (.theorem_types|has("SlotModel.refuted"))' "$out/stronger-result.json"
for check in ordered stronger; do
    cmp "$out/$check/scan/slot-bounds/slot_bounds.wasm" "$contract/target/wasm32v1-none/release/slot_bounds.wasm"
done
cargo test --manifest-path "$contract/Cargo.toml" --locked --offline --test slots_wasm
