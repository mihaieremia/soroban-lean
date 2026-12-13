use soroban_env_host::VmCaller;

pub fn present<T>(caller: &mut VmCaller<T>) -> bool {
    caller.try_mut().is_ok()
}
