set -eu
export CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=2
target=soroban_env_host::vm::dispatch::get_ledger_sequence
"$AENEAS_HOME/charon" cargo --preset=aeneas --precise-drops --no-dedup-serialized-ast --start-from "$target" --include "$target" --include 'soroban_env_host::host::{core::clone::Clone<soroban_env_host::host::Host>}' --include soroban_env_host::host::Host --include alloc::rc --opaque 'alloc::rc::_::drop_slow' --include core::cell --dest-file "$PWD/handles.llbc" -- --locked --lib >charon.log 2>&1
