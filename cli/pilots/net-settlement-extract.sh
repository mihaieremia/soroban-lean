#!/usr/bin/env bash
# Run only inside srbl's disposable copy of the lending working tree.
set -euo pipefail

cd verification/aeneas
(
  cd controller
  ./extract.sh
  ./postextract.sh ../lean/ControllerAeneas
)
(
  cd entrypoints
  ./extract.sh
)
(
  cd pool
  mkdir -p target/llbc
  "$AENEAS_HOME/charon" cargo --preset=aeneas --dest-file target/llbc/pool_aeneas.llbc
  "$AENEAS_HOME/aeneas" -backend lean -dest ../lean/PoolAeneas -split-files target/llbc/pool_aeneas.llbc
  ./postextract.sh ../lean/PoolAeneas
)
