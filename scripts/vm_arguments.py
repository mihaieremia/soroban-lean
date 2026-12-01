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


CONVERSION_BOUNDARY = {
    "host::conversion::{Host}::scvals_to_val_vec":
        "8f0a22064c37e58e756ff861937d8a2c1a8e4123922bb489c1865974578e5c08",
    "host::conversion::{Host}::to_host_val":
        "eb2cff18086dafea0d2a16230e46d6cbbf4d7bde1e2e04becdba953096691255",
    "host::metered_clone::MeteredIterator::metered_collect":
        "d10116809df5446c070275fe7542f6e1463e8ee73ce21c60d233ce4dd04a212b",
}

CONVERSION_BODY = {
    **CONVERSION_BOUNDARY,
    "host::conversion::{Host}::to_host_obj":
        "63d67e61f59f981667fe5f51cbc8b9f0f28e3ae2bad630807dc0dfe7566c8481",
}


def translation_hash(output, aeneas, llbc, name, namespace):
    translated = output / f"{name}-aeneas"
    translated.mkdir()
    with (output / f"{name}-aeneas.log").open("w") as log:
        subprocess.run([aeneas, "-backend", "lean", "-dest", translated, "-namespace", namespace,
                        "-emit-json", "-abort-on-error", llbc], stdout=log, stderr=subprocess.STDOUT, check=True)
    return hashlib.sha256((translated / "translation.json").read_bytes()).hexdigest()


def extract_scval_conversion(source, output, charon, aeneas, revision):
    boundary = [
        "--start-from", "crate::host::Host::scvals_to_val_vec",
        "--start-from", "crate::host::Host::to_host_val",
        "--opaque", "crate::host", "--opaque", "crate::budget", "--opaque", "stellar_xdr",
        "--exclude", "ark_ff",
        "--include", "crate::host::conversion::_::scvals_to_val_vec",
        "--include", "crate::host::conversion::_::to_host_val",
    ]
    full = boundary + [
        "--start-from", "crate::host::Host::to_host_obj",
        "--include", "crate::host::conversion::_::to_host_obj",
        "--include", "stellar_xdr::generated::sc_val::ScVal",
        "--include", "stellar_xdr::generated::sc_address::ScAddress",
    ]
    raw, pretty = extract(source, output, charon, revision, "scval-object-conversion", full)
    evidence = audit_bodies(raw, pretty, CONVERSION_BODY)
    llbc, pretty = extract(source, output, charon, revision, "scval-conversion-boundary", boundary)
    checked = audit_bodies(llbc, pretty, CONVERSION_BOUNDARY)
    # Aeneas currently rejects the early returns in the native object conversion
    # loops. Keep full LLBC evidence and translate the outer boundary separately.
    return {
        "native_bodies": evidence,
        "outer_boundary": checked,
        "translation_sha256": translation_hash(output, aeneas, llbc, "scval-conversion-boundary", "NativeScVal"),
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

    return {
        **evidence,
        "declared_sizes": sizes,
        "translation_sha256": translation_hash(output, aeneas, llbc, "vm-arguments", "NativeVmArguments"),
        "scval_conversion": extract_scval_conversion(source, output, charon, aeneas, revision),
    }
