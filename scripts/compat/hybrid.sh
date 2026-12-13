#!/usr/bin/env bash
# Run a mixed requirement with a recorded suggestion, then verify provider-free replay.
set -euo pipefail
cd "$(dirname "$0")/../.."
export SRBL_HOME="$PWD" CARGO_NET_OFFLINE=true GIT_ALLOW_PROTOCOL=file
unset CARGO_TARGET_DIR PYTHONPATH
out=${1:?pass a fresh output directory}
mkdir "$out"
out=$(cd "$out" && pwd)
cli=${SRBL_BIN:-srbl}
python3 benchmarks/source/corpus/prepare.py "$out/market"
jq '.properties = [.properties[0]] | .entrypoints=.properties[0].entrypoints' \
   "$out/market/spec.json" > "$out/locked.json"
cat > "$out/requirements.md" <<'END'
cap_order: Return the smaller input.
cap_order: The allocation equals whichever of requested and available is lower.
END
cat > "$out/responses.json" <<'END'
[
  {"predicate":{"operation":"min"},"domain":"all","assumptions":[]},
  {"status":"matched","domain":"all","assumptions":[],"issues":[]}
]
END
"$cli" run --mode hybrid --workspace "$out/market/contract" --out "$out/check" \
    --spec "$out/locked.json" --design "$out/requirements.md" --provider recorded \
    --responses "$out/responses.json" --jobs 3 --auto-repair --json > "$out/check.json"
jq -e '(.obligations|length) == 3 and
       [.provider.events[].stage] == ["propose", "review"] and
       [.obligations[].intent] == ["locked","locked","matched"] and
       all(.obligations[]; .status=="proved" and .replay=="passed")' "$out/check.json"
"$cli" replay --evidence "$out/check" --out "$out/replay" --jobs 3 --offline --json > "$out/replay.json"
jq -e '.status == "matched" and .provider == "offline"' "$out/replay.json"
jq -e 'all(.obligations[].checks[]; .candidate_origin=="previous")' "$out/replay/hybrid.json"
cmp "$out/check/queue/router.json" "$out/replay/queue/router.json"
