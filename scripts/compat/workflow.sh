#!/usr/bin/env bash
# Exercise the installed CLI on an isolated, locked Soroban workspace.
set -euo pipefail
cd "$(dirname "$0")/../.."
export SRBL_HOME="$PWD" CARGO_NET_OFFLINE=true GIT_ALLOW_PROTOCOL=file
bin=${SRBL_BIN:-srbl}
out=${1:?pass a fresh output directory}
mkdir "$out"
out=$(cd "$out" && pwd)
workspace=$out/contract
mkdir -p "$workspace/src"
for file in Cargo.toml Cargo.lock; do
    sed 's/^name = "fee-split-contract"$/name = "cap-state"/' "examples/fee-split/contract/$file" > "$workspace/$file"
done
cp tests/workflow/lib.rs "$workspace/src/"
cp tests/workflow/spec.json "$out/"
"$bin" setup --workspace "$workspace" --out "$out/setup" --json > "$out/setup.json"
args=(--workspace "$workspace" --spec "$out/spec.json" --jobs 2 --require-coverage --json)
"$bin" run "${args[@]}" --out "$out/session" --stop-after translate > "$out/paused.json"
"$bin" status "$out/session" --json | jq -e '.status == "paused" and .source == null'
"$bin" reset "$out/session" --stage translate --json > "$out/reset.json"
"$bin" continue "$out/session" --json > "$out/completed.json"
"$bin" report "$out/session" --json > "$out/report.json"
jq -e '.coverage.verdicts.Proven == 1 and .coverage.obligations == 2 and
       ([.properties[].obligations[].invariant.phase] | sort) == ["initialization","preservation"]' "$out/report.json"
"$bin" verify --auto "${args[@]}" --out "$out/replay" --expect "$(jq -er .receipt "$out/report.json")" > "$out/replay.json"
"$bin" report "$out/replay" --previous "$out/session" --json > "$out/comparison.json"
jq -e '.comparison.counts == {"unchanged":2}' "$out/comparison.json"

# A false requirement must produce a checked negation and no reusable credit.
code=0
"$bin" verify --auto --workspace "$workspace" --spec tests/workflow/false-rule.json \
  --out "$out/negative" --json > "$out/negative.json" || code=$?
test "$code" = 1
"$bin" report "$out/negative" --previous "$out/session" --json > "$out/negative-report.json"
jq -e '.coverage.verdicts.Refuted == 1 and .coverage.excluded == 1 and
       .properties[0].obligations[0].replay == "passed" and
       .comparison.endpoints["cap-state::step"].state == "stale"' "$out/negative-report.json"
