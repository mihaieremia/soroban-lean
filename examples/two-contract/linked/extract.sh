#!/usr/bin/env bash
set -euo pipefail
cd kernel
"$AENEAS_HOME/charon" cargo --preset=aeneas --dest-file protocol.llbc
"$AENEAS_HOME/aeneas" -backend lean -abort-on-error -use-lean-modules true -dest ../lean -subdir Protocol -split-files protocol.llbc
