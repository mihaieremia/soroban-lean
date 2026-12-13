#!/usr/bin/env bash
# The final replay rebuilds all Lean modules independently of prior binaries.
set -euo pipefail
mkdir "${1:?pass a fresh output directory}"
out=$(cd "$1" && pwd)
cd "$(dirname "$0")/../../.."
here=experiments/universal/ledger_access
export CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=1 LEAN_NUM_THREADS=1
unset PYTHONPATH LEAN_PATH LEAN_SRC_PATH
python3 -B "$here/replay_access.py" --out "$out/access"
python3 -B "$here/replay_metered.py" --access "$out/access" --out "$out/metered"
python3 -B "$here/replay_search.py" --access "$out/access" --metered "$out/metered" --out "$out/search"
