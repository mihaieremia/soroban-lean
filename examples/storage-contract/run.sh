#!/usr/bin/env bash
set -euo pipefail

root="$(cd "$(dirname "$0")" && pwd)"
exec python3 "$root/../../cli/srbl.py" verify --manifest "$root/srbl.json" --audit-check --all-features-test
