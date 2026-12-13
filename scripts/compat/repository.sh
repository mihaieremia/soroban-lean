#!/usr/bin/env bash
# Check the installed repository workflow and its provider-free evidence replay.
set -euo pipefail
export SRBL_HOME="$(cd "$(dirname "$0")/../.." && pwd)"
export CARGO_NET_OFFLINE=true MATHLIB_NO_CACHE_ON_UPDATE=1 GIT_ALLOW_PROTOCOL=file
unset CARGO_TARGET_DIR PYTHONPATH
cli=${SRBL_BIN:-srbl}
mkdir "${1:?pass a fresh directory}"
out=$(cd "$1" && pwd)
if [[ $# -ge 2 ]]; then
    workspace=$2
else
    workspace="$out/project"
    mkdir "$workspace"
    cp -R "$SRBL_HOME/tests/fixtures/quota"/{Cargo.toml,src} "$workspace/"
    sed 's/fee-split-contract/quota-policy/g' "$SRBL_HOME/experiments/wasm/fee.lock" > "$workspace/Cargo.lock"
fi
echo 'allowed: Return the smaller input.' > "$out/requirements.md"
"$cli" repo --workspace "$workspace" --design "$out/requirements.md" --out "$out/run" \
    --json > "$out/run.json"
jq -e '.status == "satisfied" and .provider.requests == 0 and
    .mode == "offline" and .require_coverage and .auto_repair and
    (.artifacts | has("repository.json") and has("repository.md") and has("junit.xml"))' "$out/run.json"
jq -e '.inventory == ["quota-policy::allowed"] and .uncovered == [] and
    .counts == {"proved":1} and .requirements[0].intent == "locked"' "$out/run/repository.json"
"$cli" status "$out/run" --json | jq -e '.status == "satisfied"'
"$cli" report "$out/run" --json | jq -e '.exit_code == 0'
"$cli" replay --evidence "$out/run" --offline --out "$out/replay" --json |
    jq -e '.status == "matched" and .provider == "offline"'
for artifact in repository.json repository.md junit.xml; do
    cmp "$out/run/$artifact" "$out/replay/$artifact"
done
