set -eu
export CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=2
target=soroban_env_host::budget::Budget::with_shadow_mode
"$AENEAS_HOME/charon" cargo --preset=aeneas --duplicate-defaulted-methods \
  --precise-drops --no-dedup-serialized-ast --start-from "$target" \
  --include soroban_env_host::budget \
  --include 'soroban_env_host::host::error::_::try_borrow_mut_or_err' \
  --include core::cell --include 'alloc::rc::_::deref' --include 'alloc::rc::_::inner' \
  --include 'core::result::_::is_ok' \
  --dest-file "$PWD/shadow.llbc" -- --locked --lib >charon.log 2>&1
