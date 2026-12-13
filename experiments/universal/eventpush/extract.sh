set -eu
export CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=2
includes=(soroban_env_host::events::internal::_::record soroban_env_host::events::internal::InternalEventsBuffer soroban_env_host::events::internal::EventError soroban_env_host::events::internal::InternalEvent soroban_env_host::host::metered_clone::MeteredContainer::charge_bulk_init_cpy soroban_env_host::host::metered_clone::charge_shallow_copy soroban_env_host::host::metered_clone::charge_heap_alloc soroban_env_host::host::declared_size stellar_xdr::generated::contract_cost_type::ContractCostType core::result::_::branch core::result::_::from_residual)
flags=()
for i in "${includes[@]}";do flags+=(--include "$i"); done
"$AENEAS_HOME/charon" cargo --preset=aeneas --start-from soroban_env_host::events::internal::InternalEventsBuffer::record "${flags[@]}" "$@" --dest-file "$PWD/live.llbc" -- --locked --lib >charon.log 2>&1
