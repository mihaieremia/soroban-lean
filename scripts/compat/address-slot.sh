#!/usr/bin/env bash
# Synthetic mixed specification exercise, exclusively recorded and offline.
set -euo pipefail
export SRBL_HOME="$(cd "$(dirname "$0")/../.." && pwd)"
export CARGO_NET_OFFLINE=true MATHLIB_NO_CACHE_ON_UPDATE=1 GIT_ALLOW_PROTOCOL=file
unset CARGO_TARGET_DIR PYTHONPATH
cli=${SRBL_BIN:-srbl}
mkdir "${1:?pass a fresh output directory}"
out=$(cd "$1" && pwd)
cp -R "$SRBL_HOME/tests/fixtures/berth-planner" "$out/project"
if [[ ${2:-} == --nested ]]; then
    src="$out/project/src"
    mkdir "$src/nested"
    tail -n +2 "$src/lib.rs" > "$src/nested/berth.rs"
    printf '#![no_std]\nmod nested;\n' > "$src/lib.rs"
    printf 'pub mod berth;\n' > "$src/nested/mod.rs"
fi
sed 's/fee-split-contract/berth-planner/g' "$SRBL_HOME/experiments/wasm/fee.lock" > "$out/project/Cargo.lock"
cat > "$out/responses.json" <<'JSON'
[
  {"status":"matched","domain":"all","assumptions":[],"issues":[]},
  {"predicate":{"operation":"expr","formula":"ifle(y,x,0,sub(y,x))"},"domain":"all","assumptions":[]},
  {"status":"matched","domain":"all","assumptions":[],"issues":[]},
  {"predicate":{"operation":"expr","formula":"add(x,mul(2,y))"},"domain":"representable","assumptions":[]},
  {"status":"matched","domain":"representable","assumptions":[],"issues":[]},
  {"operation":"write","key":"carrier","authorize":"carrier","value":"count","storage":"persistent","type":"u32"},
  {"status":"matched","domain":"success","assumptions":[],"issues":[]},
  {"operation":"read","key":"carrier","missing":0,"storage":"persistent","type":"u32"},
  {"status":"matched","domain":"success","assumptions":[],"issues":[]}
]
JSON
"$cli" repo --workspace "$out/project" --design "$out/project/requirements.md" \
    --mode hybrid --provider recorded --responses "$out/responses.json" \
    --jobs 3 --out "$out/run" --json > "$out/run.json"
jq -e '.status == "satisfied" and .provider.requests == 9 and
    (.obligations|length) == 5 and
    all(.obligations[]; .intent == "matched" and .replay == "passed" and .correspondence == "open") and
    ([.obligations[]|select(.status=="proved")]|length) == 3 and
    ([.obligations[]|select(.status=="checked_under_model")|.theorem_types|keys[]]|sort) ==
    ["AddressSlot.committed","AddressSlot.denied","AddressSlot.history_frame",
     "AddressSlot.history_induction","AddressSlot.history_readback","AddressSlot.lookup","AddressSlot.transition"] and
    (.obligations[]|select(.id=="design-L2")|.domain.conditions == [])' "$out/run.json"
"$cli" replay --offline --jobs 3 --evidence "$out/run" --out "$out/replay" --json |
    jq -e '.status == "matched" and .provider == "offline"'
for artifact in repository.md repository.json junit.xml; do
    cmp "$out/run/$artifact" "$out/replay/$artifact"
done
