"""Extract and audit the pinned Protocol 28 VM argument boundary."""

import hashlib
import re
import subprocess

from storage_admission import audit_bodies, extract

BODIES = {
    "host_object::{Host}::absolute_to_relative":
        "65cc08f7634aec7c44a6d4547fcbc674c0a71aa5c19da2db57c86780de51e940",
    "host_object::{Host}::relative_to_absolute":
        "1dee64ad6068e0c1537a1d46701dc1ea49c8fbcf8025898a4070c49eb58e2c89",
    "host_object::is_relative_object_handle":
        "5f8c19445f6fb2dd628cbb05b8783afe7583473efbd2ae0cf163d50d351d1868",
    "host_object::handle_to_index":
        "daf358080136177b39b88db1b4f9895c9eff64e54fe0fe123d70c5985e4039b8",
    "host_object::index_to_handle":
        "572cec6b03feca941657fec36a653baa9463246ad36099e429df8b2106a966e5",
    "vm::{Vm}::invoke_function_raw":
        "903ea942c4a305ec1f016a49815e2849d3c5cfa782f51afcf4f6290f45edc5e7",
    "host::metered_clone::MeteredContainer::charge_bulk_init_cpy":
        "b4de1c433df376a2695a6b9d24a82eecc91bf8007659ddfcd0d3344eff0d103d",
}


def extract_vm_arguments(source, output, charon, aeneas, revision):
    flags = [
        "--start-from", "crate::vm::Vm::invoke_function_raw",
        "--start-from", "crate::host::Host::absolute_to_relative",
        "--start-from", "crate::host::Host::relative_to_absolute",
        "--opaque", "crate::host", "--opaque", "crate::budget", "--opaque", "crate::vm",
        "--include", "crate::vm::_::invoke_function_raw", "--exclude", "ark_ff",
    ]
    llbc, pretty = extract(source, output, charon, revision, "vm-arguments", flags)
    evidence = audit_bodies(llbc, pretty, BODIES)

    declared = (source / "soroban-env-host/src/host/declared_size.rs").read_text()
    sizes = {}
    for typ, expected in (("Object", 8), ("Value", 16)):
        match = re.search(rf"(?m)^impl_declared_size_type!\({typ}, (\d+)\);$", declared)
        if not match or int(match[1]) != expected:
            raise ValueError(f"VM argument declared size drifted: {typ}")
        sizes[typ] = int(match[1])
    match = re.search(r"impl<C> DeclaredSizeForMetering for Vec<C>\s*\{\s*const DECLARED_SIZE: u64 = (\d+);",
                      declared)
    if not match or int(match[1]) != 24:
        raise ValueError("VM argument vector header size drifted")
    sizes["Vec"] = int(match[1])
    vm = (source / "soroban-env-host/src/vm.rs").read_text()
    if not re.search(r"(?ms)^    pub\(crate\) fn metered_func_call\(\n.*?"
                     r"Result<Val, HostError> \{\n        host\.charge_budget\("
                     r"ContractCostType::InvokeVmFunction, None\)\?;", vm):
        raise ValueError("InvokeVmFunction charge no longer starts the export entry")

    translated = output / "vm-arguments-aeneas"
    translated.mkdir()
    with (output / "vm-arguments-aeneas.log").open("w") as log:
        subprocess.run([aeneas, "-backend", "lean", "-dest", translated, "-namespace", "NativeVmArguments",
                        "-emit-json", "-abort-on-error", llbc], stdout=log, stderr=subprocess.STDOUT, check=True)
    metadata = hashlib.sha256((translated / "translation.json").read_bytes()).hexdigest()
    return {**evidence, "declared_sizes": sizes, "translation_sha256": metadata}
