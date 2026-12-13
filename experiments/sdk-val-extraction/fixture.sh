#!/usr/bin/env bash
# Fresh Wasm -> ABI -> generated codec -> extracted native SDK dictionary proof.
set -euo pipefail
export CARGO_NET_OFFLINE=true GIT_ALLOW_PROTOCOL=file MATHLIB_NO_CACHE_ON_UPDATE=1
export CARGO_BUILD_JOBS=2 LEAN_NUM_THREADS=2
unset CARGO_TARGET_DIR PYTHONPATH LEAN_PATH
mkdir "${1:?pass a fresh output directory}"
out=$(cd "$1" && pwd)
cd "$(dirname "$0")/../.."
d=experiments/sdk-val-extraction
mkdir -p "$out/contract/src"
cp "$d/Optional.rs" "$out/contract/src/lib.rs"
cp experiments/strict/Contract.toml "$out/contract/Cargo.toml"
cp experiments/strict/contract.lock "$out/contract/Cargo.lock"
stellar contract build --manifest-path "$out/contract/Cargo.toml" --locked --out-dir "$out"
wasm="$out/strict_registry.wasm"
PYTHONPATH=cli python3 -B - "$wasm" "$out/schema.json" <<'PY'
from pathlib import Path
import json
import sys
from srbl_core.type_compiler import extract
Path(sys.argv[2]).write_text(json.dumps(extract(sys.argv[1]), indent=2) + "\n")
PY
args=()
if [[ -n "${2:-}" ]]; then args=(--cargo-target "$2"); fi
python3 -B "$d/bind.py" --schema "$out/schema.json" --out "$out/proof" "${args[@]}"
jq -e '.replay == "passed" and .production_host == "open" and
  .source_correspondence == "open" and .compiled_wasm == "open" and
  (.slots | length) == 8 and
  ([.slots[] | select(.status == "conditional")] | length) == 6 and
  ([.slots[] | .dependency // empty] | unique | sort) ==
    ["SDKVal.sdk_option_bool","SDKVal.sdk_option_i32","SDKVal.sdk_option_u32_composed"] and
  ([.slots | to_entries[] | select(.value.status == "open") | .key] | sort) ==
    ["wide::input:0","wide::output:0"]' "$out/proof/bindings.json"
python3 -B "$d/wrong_model.py" "$out/proof/initial"
