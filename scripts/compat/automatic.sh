#!/usr/bin/env bash
# Independent requirements and an alternative rule for a synthetic contract.
set -euo pipefail
export SRBL_HOME="$(cd "$(dirname "$0")/../.." && pwd)"
export CARGO_NET_OFFLINE=true MATHLIB_NO_CACHE_ON_UPDATE=1
unset CARGO_TARGET_DIR PYTHONPATH
mkdir "${1:?pass a fresh directory}"
cd "$1"
mkdir project
cp -R "$SRBL_HOME/tests/fixtures/quota"/{Cargo.toml,src} project/
sed 's/fee-split-contract/quota-policy/g' "$SRBL_HOME/experiments/wasm/fee.lock" >project/Cargo.lock
sed -n '/^```json$/,/^```$/p' "$SRBL_HOME/docs/tutorials/automatic.md" | sed '1d;$d' >rules.json
jq '.packages["quota-policy"].allowed = {source:"alternate policy",operation:"max"}' rules.json >other.json
verify_source() {
  local name=$1
  shift
  "${SRBL_BIN:-srbl}" verify --auto --workspace project --out "$name" --json "$@" >"$name.json"
}
verify_source both --rules rules.json --jobs 2
jq -e '.coverage.source_attempts.proved_under_assumptions == 2 and
       .coverage.known_endpoints == 1 and (.sha256 | length == 64)' both.json
status=0
verify_source alternate --rules other.json || status=$?
test "$status" -eq 1
jq -e '.packages["quota-policy"].endpoints.allowed |
       .status == "refuted" and .replay == "passed" and .counterexample.inputs == [2,1]' alternate.json
