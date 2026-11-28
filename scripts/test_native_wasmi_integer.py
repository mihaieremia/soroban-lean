#!/usr/bin/env python3
"""Check the pinned Wasmi integer kernels against the Lean Wasm model."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tomllib
from typing import NamedTuple


ROOT = Path(__file__).resolve().parents[1]
EXAMPLE = ROOT / "examples/native-wasmi-integer"
PACKAGE = "wasmi_core"
VERSION = "0.13.0"
ARCHIVE_SHA256 = "dcf1a7db34bff95b85c261002720c00c3a6168256dcb93041d3fa2054d19856a"
ENGINE_SHA256 = "3c596eadd9cbbbef8a33972972bd3c482de5ad44f42a3e8f2c69be21ec8e6d00"
KERNEL_SOURCE = "src/value.rs"
UNTYPED_SOURCE = "src/untyped.rs"
SOURCE_HASHES = {
    KERNEL_SOURCE: "affce52d37546b1b41fe370a2da220179fdf55f05b069eb215ebbe0150f1f88b",
    "src/trap.rs": "1170473fc6c542ae4643df6019994b75023ea63826659f86533c516207f57637",
    UNTYPED_SOURCE: "991480db448bd06a14206d63b80cf9941205e8fd85cf9a4bbf63469eafc05c7a",
}
ENTRY = "src/lib.rs"
EXTERNAL_LEAN = "NativeWasmi/Code/FunsExternal.lean"

BIT_OPERATOR_MACRO = "macro_rules! op { ( $operator:tt ) => {{ |lhs, rhs| lhs $operator rhs }}; }"
BIT_OPERATIONS = (
    ("And", "and"), ("Or", "or"), ("Xor", "xor"), ("Shl", "shl"),
    ("ShrS", "shr_s"), ("ShrU", "shr_u"), ("Rotl", "rotl"), ("Rotr", "rotr"),
)
COMPARISONS = (
    ("Eq", "eq"), ("Ne", "ne"),
    ("LtS", "lt_s"), ("LtU", "lt_u"), ("LeS", "le_s"), ("LeU", "le_u"),
    ("GtS", "gt_s"), ("GtU", "gt_u"), ("GeS", "ge_s"), ("GeU", "ge_u"),
)
BOOL_ENCODING = "impl_from_unsigned_prim!(bool, u8, u16, u32, u64,);"
UNARY_OPERATIONS = (
    ("Clz", "clz", "leading_zeros"),
    ("Ctz", "ctz", "trailing_zeros"),
    ("Popcnt", "popcnt", "count_ones"),
)


class Conversion(NamedTuple):
    variant: str
    operation: str
    operand: str
    result: str
    trait: str
    parameter: str
    method: str


CONVERSIONS = (
    Conversion("I32WrapI64", "i32_wrap_i64", "i64", "i32", "WrapInto", "i32", "wrap_into"),
    Conversion("I64ExtendI32S", "i64_extend_i32_s", "i32", "i64", "ExtendInto", "i64", "extend_into"),
    Conversion("I64ExtendI32U", "i64_extend_i32_u", "u32", "i64", "ExtendInto", "i64", "extend_into"),
    Conversion("I32Extend8S", "i32_extend8_s", "i32", "i32", "SignExtendFrom", "i8", "sign_extend_from"),
    Conversion("I32Extend16S", "i32_extend16_s", "i32", "i32", "SignExtendFrom", "i16", "sign_extend_from"),
    Conversion("I64Extend8S", "i64_extend8_s", "i64", "i64", "SignExtendFrom", "i8", "sign_extend_from"),
    Conversion("I64Extend16S", "i64_extend16_s", "i64", "i64", "SignExtendFrom", "i16", "sign_extend_from"),
    Conversion("I64Extend32S", "i64_extend32_s", "i64", "i64", "SignExtendFrom", "i32", "sign_extend_from"),
)


class Kernel(NamedTuple):
    root: str
    theorem: str
    native: str
    wrapper: str
    upstream_dispatch: str | None = None


def digest(data):
    return hashlib.sha256(data).hexdigest()


def verify_lock(host, inventory):
    revision = inventory["host_revision"]
    lock = subprocess.check_output(["git", "-C", str(host), "show", f"{revision}:Cargo.lock"])
    packages = tomllib.loads(lock.decode())["package"]
    core = [p for p in packages if p["name"] == PACKAGE]
    engine = [p for p in packages if p["name"] == "soroban-wasmi"]
    if len(core) != 1 or (core[0]["version"], core[0].get("checksum")) != (
        VERSION, ARCHIVE_SHA256,
    ):
        raise ValueError("host lockfile does not resolve the expected wasmi_core package")
    if len(engine) != 1 or (engine[0]["version"], engine[0].get("checksum")) != (
        inventory["wasmi"], ENGINE_SHA256,
    ) or PACKAGE not in engine[0]["dependencies"]:
        raise ValueError("host lockfile does not record the expected Soroban Wasmi dependency")
    return lock


def kernels():
    for width in (32, 64):
        specs = (
            ("add", "i", "ArithmeticOps"),
            ("sub", "i", "ArithmeticOps"),
            ("mul", "i", "ArithmeticOps"),
            ("divS", "i", "Integer"),
            ("divU", "u", "Integer"),
            ("remS", "i", "Integer"),
            ("remU", "u", "Integer"),
        )
        for op, sign, trait in specs:
            primitive = f"{sign}{width}"
            method = op[:3]
            suffix = op if trait == "ArithmeticOps" else f"{method}_{op[-1].lower()}"
            root = f"proof_i{width}_{suffix}"
            theorem = f"NativeWasmi.Bridge.i{width}_{op}"
            native = f"{PACKAGE}::value::{{impl {PACKAGE}::value::{trait}<{primitive}> for {primitive}}}::{method}"
            result = primitive if trait == "ArithmeticOps" else f"Result<{primitive}, TrapCode>"
            wrapper = (
                f"pub fn {root}(lhs: {primitive}, rhs: {primitive})"
                f" -> {result} {{ <{primitive} as value::{trait}<{primitive}>>::{method}(lhs, rhs) }}\n"
            )
            yield Kernel(root, theorem, native, wrapper)


def bit_kernels(untyped):
    """Specialize each pinned binary callback to its primitive Wasmi operands."""
    compact = re.sub(r"\s+", "", untyped)
    if compact.count(re.sub(r"\s+", "", BIT_OPERATOR_MACRO)) != 1:
        raise ValueError("unexpected Wasmi bitwise operator macro")
    for width in (32, 64):
        for variant, operation in BIT_OPERATIONS:
            method = f"i{width}_{operation}"
            pattern = rf"pub fn {method}\(self, rhs: Self\) -> Self \{{\s+([^\n]+)\s+\}}"
            matches = list(re.finditer(pattern, untyped))
            if len(matches) != 1:
                raise ValueError(f"expected one Wasmi bitwise method: {method}")
            match = matches[0]
            scalar = f"{'u' if operation == 'shr_u' else 'i'}{width}"
            root = f"proof_{method}"
            native = f"{PACKAGE}::{root}"
            callback = match[1].strip()
            operator = re.fullmatch(rf"self.execute_binary::<{scalar}, _>\(rhs, op!\(([&|^])\)\)", callback)
            shift = re.fullmatch(
                rf"self.execute_binary::<{scalar}, _>\(rhs, \|lhs, rhs\| lhs\.(shl|shr)\(rhs & (0x[0-9A-F]+)\)\)",
                callback,
            )
            if operator:
                expression = f"lhs {operator[1]} rhs"
            elif shift:
                # Rust's shift operators invoke the primitive Shl/Shr methods.
                token = {"shl": "<<", "shr": ">>"}[shift[1]]
                expression = f"lhs {token} (rhs & {shift[2]})"
            elif operation in ("rotl", "rotr") and callback == (
                f"self.execute_binary(rhs, <{scalar} as Integer<{scalar}>>::{operation})"
            ):
                expression = f"<{scalar} as value::Integer<{scalar}>>::{operation}(lhs, rhs)"
                native = f"{PACKAGE}::value::{{impl {PACKAGE}::value::Integer<{scalar}> for {scalar}}}::{operation}"
            else:
                raise ValueError(f"unexpected Wasmi bitwise callback: {method}")
            theorem = variant[:1].lower() + variant[1:]
            wrapper = f"pub fn {root}(lhs: {scalar}, rhs: {scalar}) -> {scalar} {{ {expression} }}\n"
            yield Kernel(root, f"NativeWasmi.Bridge.i{width}_{theorem}", native, wrapper, match[0])


def comparison_kernels(untyped):
    """Expose first-order comparison callbacks and the native boolean word encoding."""
    if re.sub(r"\s+", "", untyped).count(re.sub(r"\s+", "", BOOL_ENCODING)) != 1:
        raise ValueError("unexpected Wasmi boolean word encoding")
    for width in (32, 64):
        for variant, operation in (*COMPARISONS, ("Eqz", "eqz")):
            method = f"i{width}_{operation}"
            scalar = f"{'u' if operation.endswith('_u') else 'i'}{width}"
            parameters = f"lhs: {scalar}"
            if operation == "eqz":
                callback = r"self.execute_unary::<" + scalar + r", bool>\(\|value\| value == 0\)"
                pattern = rf"pub fn {method}\(self\) -> Self \{{\s+{callback}\s+\}}"
                expression = "lhs == 0"
            else:
                callback = rf"self.execute_binary::<{scalar}, bool>\(rhs, op!\((==|!=|<=|>=|<|>)\)\)"
                pattern = rf"pub fn {method}\(self, rhs: Self\) -> Self \{{\s+{callback}\s+\}}"
                parameters += f", rhs: {scalar}"
            matches = list(re.finditer(pattern, untyped))
            if len(matches) != 1:
                raise ValueError(f"expected one Wasmi comparison callback: {method}")
            if operation != "eqz":
                expression = f"lhs {matches[0][1]} rhs"
            root = f"proof_{method}"
            theorem = f"NativeWasmi.Bridge.i{width}_{variant[0].lower()}{variant[1:]}"
            wrapper = f"pub fn {root}({parameters}) -> u64 {{ ({expression}) as u64 }}\n"
            yield Kernel(root, theorem, f"{PACKAGE}::{root}", wrapper, matches[0][0])


def unary_kernels(untyped):
    compact = re.sub(r"\s+", "", untyped)
    for width in (32, 64):
        scalar = f"i{width}"
        for _, operation, method in UNARY_OPERATIONS:
            name = f"i{width}_{operation}"
            trait = f"<{scalar} as Integer<{scalar}>>::{method}"
            source = f"pub fn {name}(self) -> Self {{ self.execute_unary({trait}) }}"
            if compact.count(re.sub(r"\s+", "", source)) != 1:
                raise ValueError(f"expected one Wasmi unary integer callback: {name}")
            root = f"proof_{name}"
            wrapper = (
                f"pub fn {root}(value: {scalar}) -> {scalar} "
                f"{{ <{scalar} as value::Integer<{scalar}>>::{method}(value) }}\n"
            )
            native = f"{PACKAGE}::value::{{impl {PACKAGE}::value::Integer<{scalar}> for {scalar}}}::{method}"
            yield Kernel(root, f"NativeWasmi.Bridge.{name}", native, wrapper, source)


def conversion_kernels(untyped):
    compact = re.sub(r"\s+", "", untyped)
    for spec in CONVERSIONS:
        trait = f"{spec.trait}<{spec.parameter}>"
        path = f"<{spec.operand} as {trait}>::{spec.method}"
        source = f"pub fn {spec.operation}(self) -> Self {{ self.execute_unary({path}) }}"
        if compact.count(re.sub(r"\s+", "", source)) != 1:
            raise ValueError(f"expected one Wasmi integer conversion callback: {spec.operation}")
        root = f"proof_{spec.operation}"
        wrapper = (
            f"pub fn {root}(value: {spec.operand}) -> {spec.result} "
            f"{{ <{spec.operand} as value::{trait}>::{spec.method}(value) }}\n"
        )
        native = f"{PACKAGE}::value::{{impl {PACKAGE}::value::{trait} for {spec.operand}}}::{spec.method}"
        yield Kernel(root, f"NativeWasmi.Bridge.{spec.operation}", native, wrapper, source)


def check(args):
    inventory = json.loads((ROOT / "coverage/protocol-30.json").read_text())
    lock = verify_lock(args.host, inventory)
    if digest(args.crate.read_bytes()) != ARCHIVE_SHA256:
        raise ValueError("wasmi_core archive does not match the pinned host lockfile checksum")

    output = args.output.resolve()
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty output directory: {output}")
    source_root = output / "source"
    source_root.mkdir(parents=True)
    subprocess.run(["tar", "-xf", str(args.crate.resolve()), "-C", str(source_root)], check=True)
    source = source_root / f"{PACKAGE}-{VERSION}"
    for filename, sha256 in SOURCE_HASHES.items():
        if digest((source / filename).read_bytes()) != sha256:
            raise ValueError(f"unexpected source hash for {filename}")

    # First-order roots forward trait calls or specialize the pinned callbacks.
    (source / "Cargo.lock").write_bytes(lock)
    untyped = (source / UNTYPED_SOURCE).read_text()
    operations = (
        *kernels(), *bit_kernels(untyped), *comparison_kernels(untyped),
        *unary_kernels(untyped), *conversion_kernels(untyped),
    )
    with (source / ENTRY).open("ab") as entry:
        entry.write(("\n" + "".join(kernel.wrapper for kernel in operations)).encode())

    extraction = output / "proof"
    command = [
        sys.executable, str(ROOT / "scripts/extract.py"),
        "--manifest", str(source / "Cargo.toml"),
        "--output", str(extraction),
        "--name", "NativeWasmi",
        "--bridge", str(EXAMPLE / "Bridge.lean"),
        "--external-models", str(EXAMPLE),
        "--check",
    ]
    for kernel in operations:
        command.extend(("--root", f"crate::{kernel.root}", "--theorem", kernel.theorem))
    for flag in ("charon", "aeneas", "aeneas_library"):
        value = getattr(args, flag)
        if value is not None:
            command.extend((f"--{flag.replace('_', '-')}", str(value.resolve())))
    if args.offline:
        command.append("--cargo-arg=--offline")
    subprocess.run(command, check=True)

    evidence = json.loads((extraction / "extraction.json").read_text())
    if not evidence["lean_build_checked"] or set(evidence["checked_theorems"]) != {
        kernel.theorem for kernel in operations
    }:
        raise ValueError("extraction did not audit all requested kernel theorems")
    if evidence["translated_local_sources_sha256"].get(KERNEL_SOURCE) != SOURCE_HASHES[KERNEL_SOURCE]:
        raise ValueError("expected Wasmi kernel source was not translated")
    entry_sha256 = digest((source / ENTRY).read_bytes())
    if evidence["translated_local_sources_sha256"].get(ENTRY) != entry_sha256:
        raise ValueError("expected Wasmi extraction entry source was not translated")
    if evidence["opaque_items"] or evidence["external_models_sha256"] != {
        EXTERNAL_LEAN: digest((EXAMPLE / "FunsExternal.lean").read_bytes())
    }:
        raise ValueError("extraction used unexpected external models")

    translation = json.loads((extraction / "translation.json").read_text())
    functions = {function["rust_name"]: function for function in translation["functions"]}
    expected_external = {
        f"core::num::{{{ty}}}::wrapping_rem" for ty in ("i32", "i64", "u32", "u64")
    } | {
        f"core::num::{{{ty}}}::{method}"
        for ty in ("i32", "i64") for method in ("trailing_zeros", "count_ones")
    }
    if translation["crate"] != PACKAGE or {
        name for name, function in functions.items() if function["is_opaque"]
    } != expected_external:
        raise ValueError("translation opacity differs from the audited standard library primitives")

    trap = next((ty for ty in translation["types"] if ty["rust_name"] == "wasmi_core::trap::TrapCode"), {})
    if not trap.get("is_local") or trap.get("source", {}).get("file") != "src/trap.rs":
        raise ValueError("the native trap type was not translated")

    results = []
    for kernel in operations:
        function = functions.get(kernel.native, {})
        scalar_source = ENTRY if kernel.native == f"{PACKAGE}::{kernel.root}" else KERNEL_SOURCE
        if not function.get("is_local") or function.get("is_opaque") or (
            function.get("source", {}).get("file") != scalar_source
        ):
            raise ValueError(f"native kernel was not translated: {kernel.native}")
        result = {
            "rust_function": kernel.native, "lean_function": function["lean_name"], "theorem": kernel.theorem,
        }
        if kernel.upstream_dispatch is not None:
            result["upstream_dispatch"] = {"source": UNTYPED_SOURCE, "excerpt": kernel.upstream_dispatch}
            result["specialized_entry"] = kernel.wrapper.strip()
        results.append(result)

    report = {
        "scope": "pinned-rust-wasmi-scalar-kernels",
        "protocol": inventory["protocol"],
        "host_revision": inventory["host_revision"],
        "host_lock_sha256": digest(lock),
        "wasmi_version": inventory["wasmi"],
        "wasmi_core_version": VERSION,
        "wasmi_core_archive_sha256": ARCHIVE_SHA256,
        "upstream_sources_sha256": SOURCE_HASHES,
        "extraction_entry_sha256": entry_sha256,
        "standard_library_models": sorted(expected_external),
        "bitwise_operator_macro": {"source": UNTYPED_SOURCE, "excerpt": BIT_OPERATOR_MACRO},
        "bitwise_source_boundary": (
            "Bitwise and shift roots specialize the pinned UntypedValue callbacks to primitive "
            "operands. They expand op! and use the primitive shift operators for Shl/Shr. "
            "Rotation roots call the original Integer trait methods with Aeneas models for "
            "the Rust rotate primitives. Generic function-pointer dispatch and UntypedValue "
            "conversions use the source-level dispatch model."
        ),
        "comparison_source_boundary": (
            "First-order roots specialize the pinned comparison callbacks to primitive operands "
            "and exercise the native conversion of a Rust bool into a 64-bit stack word."
        ),
        "unary_source_boundary": (
            "Unary roots call the original Wasmi Integer trait methods. Leading zeros uses "
            "Aeneas's Rust primitive model. Trailing zeros and population count use explicit "
            "models of the respective Rust standard library primitives."
        ),
        "conversion_source_boundary": (
            "Conversion roots call the original Wasmi WrapInto, ExtendInto and SignExtendFrom "
            "implementations with Aeneas's primitive Rust integer cast semantics."
        ),
        "kernels": results,
        "extraction_report": "proof/extraction.json",
    }
    report_path = output / "native-wasmi-integer.json"
    report_path.write_text(json.dumps(report, indent=2) + "\n")
    print(report_path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--host", type=Path, required=True, help="checkout with the pinned host commit")
    parser.add_argument("--crate", type=Path, required=True, help="original wasmi_core-0.13.0.crate archive")
    parser.add_argument("--output", type=Path, required=True, help="empty evidence directory")
    parser.add_argument("--charon", type=Path)
    parser.add_argument("--aeneas", type=Path)
    parser.add_argument("--aeneas-library", type=Path, help="local Aeneas backends/lean checkout")
    parser.add_argument("--offline", action="store_true", help="use only cached Cargo packages")
    args = parser.parse_args()
    try:
        check(args)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native Wasmi integer extraction failed: {error}\n")


if __name__ == "__main__":
    main()
