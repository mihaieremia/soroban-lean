set -eu
f='soroban_env_host::host_object'
g='soroban_env_host::host::{_}::check_obj_integrity'
CARGO_BUILD_JOBS=1 CARGO_NET_OFFLINE=true CARGO_TARGET_DIR="$PWD/target" "$AENEAS_HOME/charon" cargo --preset=aeneas --no-dedup-serialized-ast --precise-drops --include "$g" --include "$f" --include 'soroban_env_host::host_object::HostObject' --include 'soroban_env_common::val::Tag' --dest-file "$PWD/full.llbc" -- --locked --lib >full.log 2>&1
