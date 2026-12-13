#!/usr/bin/env bash
set -eu
case " $* " in
 *" --crate-name soroban_env_host "*) exec "$@" "--emit=mir=$MIR_PATH" ;;
 *) exec "$@" ;;
esac
