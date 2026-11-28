#!/usr/bin/env python3
"""Check exact x/2 instantiation, guarded arena lookup and instruction addresses."""

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tomllib

from test_native_wasmi_dispatch import read_source, require
from test_native_wasmi_integer import ENGINE_SHA256, ROOT, digest, verify_lock


EXAMPLE = ROOT / "examples/native-dispatch-x2"
SOURCE = EXAMPLE / "WasmiAddress.lean"
PROBE = EXAMPLE / "WasmiAddressProbe.rs"
NAME = "NativeDispatchX2.WasmiAddress"
THEOREMS = [f"{NAME}.{name}" for name in (
    "resolve_foreign", "resolve_append", "func_index_roundtrip",
    "initialized_instance", "linked_import", "fixture_ready", "fresh_fixture_ready",
)]
ARTIFACT = f"{NAME}.exact_fixture_shape"
ARTIFACT_SHA256 = "c87031f3c59f06c8d4f48383e2e29393502961eae4d45e424727ac7c5d3a3446"
ARENA = "wasmi_arena"
ARENA_VERSION = "0.4.1"
ARENA_SHA256 = "104a7f73be44570cac297b3035d76b169d6599637631cf37a1703326a0727073"
STORE = "src/store.rs"
FUNC = "src/func/mod.rs"
LINKER = "src/linker.rs"
MODULE = "src/module/mod.rs"
BUILDER = "src/instance/builder.rs"
INSTANCE = "src/instance/mod.rs"
INSTANTIATE = "src/module/instantiate/mod.rs"
PRE = "src/module/instantiate/pre.rs"
CODE_MAP = "src/engine/code_map.rs"
BODY_BUILDER = "src/engine/func_builder/inst_builder.rs"
ENGINE = "src/engine/mod.rs"
STACK = "src/engine/stack/mod.rs"
FRAMES = "src/engine/stack/frames.rs"
EXECUTOR = "src/engine/executor.rs"
CACHE = "src/engine/cache.rs"

# These read-only accessors expose the Rust indices and Arc identity to the probe.
ACCESSORS = {
    STORE: """
impl StoreInner {
    pub(crate) fn native_x2_store_idx(&self) -> StoreIdx {
        self.store_idx
    }
}
""",
    FUNC: """
impl<T> TrampolineEntity<T> {
    pub(crate) fn native_x2_same_arc(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.closure, &other.closure)
    }
}
""",
    CODE_MAP: """
impl CodeMap {
    pub(super) fn native_x2_body_start(&self, compiled: CompiledFunc) -> (usize, usize) {
        let start = self.header(compiled).iref().to_usize();
        assert!(matches!(self.instrs.get(start + 1),
            Some(Instruction::Call(index)) if index.to_u32() == 0));
        assert!(self.instrs.get(start + 2).is_some());
        (compiled.into_usize(), start)
    }
}
""",
    ENGINE: """
impl Engine {
    pub(crate) fn native_x2_body_start(&self, compiled: CompiledFunc) -> (usize, usize) {
        self.inner.res.read().code_map.native_x2_body_start(compiled)
    }
}
""",
    LINKER: '\ninclude!("native_x2_address_probe.rs");\n',
    "src/lib.rs": "\npub use self::linker::native_x2_address_probe;\n",
}
RUNNER = """fn main() {
    let wasm = include_bytes!("../contract.wasm");
    println!("{:?}", soroban_wasmi::native_x2_address_probe(wasm));
}
"""


def sources(args, inventory):
    package = f"soroban-wasmi-{inventory['wasmi']}"
    files = {path: read_source(args.engine, package, path, ENGINE_SHA256) for path in (
        STORE, FUNC, LINKER, MODULE, BUILDER, INSTANCE, INSTANTIATE, PRE, CODE_MAP, BODY_BUILDER,
        ENGINE, STACK, FRAMES, EXECUTOR, CACHE,
    )}
    arena_paths = ("src/lib.rs", "src/guarded.rs")
    files.update({f"{ARENA}/{path}": read_source(args.arena, f"{ARENA}-{ARENA_VERSION}", path, ARENA_SHA256)
                  for path in arena_paths})
    excerpts = []

    def at(path, *snippets):
        for text in snippets:
            require(files[path][0], path, text, excerpts)

    at(f"{ARENA}/src/lib.rs", """
        fn next_index(&self) -> Idx { Idx::from_usize(self.entities.len()) }
    """, """
        pub fn alloc(&mut self, entity: T) -> Idx {
            let index = self.next_index();
            self.entities.push(entity);
            index
        }
    """, """
        pub fn get(&self, index: Idx) -> Option<&T> {
            self.entities.get(index.into_usize())
        }
    """, """
        pub fn get_mut(&mut self, index: Idx) -> Option<&mut T> {
            self.entities.get_mut(index.into_usize())
        }
    """)
    at(f"{ARENA}/src/guarded.rs", """
        pub fn new(guard_idx: GuardIdx, entity_idx: EntityIdx) -> Self { Self { guard_idx, entity_idx, } }
    """, """
        pub fn entity_index(&self, guard_index: GuardIdx) -> Option<EntityIdx> {
            if self.guard_idx.into_usize() != guard_index.into_usize() {
                return None;
            }
            Some(self.entity_idx)
        }
    """)
    at(STORE,
       "pub type Stored<Idx> = GuardedEntity<StoreIdx, Idx>;",
       "fn wrap_stored<Idx>(&self, entity_idx: Idx) -> Stored<Idx> { Stored::new(self.store_idx, entity_idx) }",
       "stored.entity_index(self.store_idx).unwrap_or_else(||",
       """
        pub fn alloc_instance(&mut self) -> Instance {
            let instance = self.instances.alloc(InstanceEntity::uninitialized());
            Instance::from_inner(self.wrap_stored(instance))
        }
       """, """
        let idx = self.unwrap_stored(instance.as_inner());
        let uninit = self.instances.get_mut(idx)
            .unwrap_or_else(|| panic!("missing entity for the given instance: {instance:?}"));
        assert!(!uninit.is_initialized(), "encountered an already initialized instance: {uninit:?}",);
        *uninit = init;
       """,
       "self.resolve(instance.as_inner(), &self.instances)",
       """
        pub fn alloc_func(&mut self, func: FuncEntity) -> Func {
            let idx = self.funcs.alloc(func);
            Func::from_inner(self.wrap_stored(idx))
        }
       """,
       "let entity_index = self.unwrap_stored(func.as_inner()); self.funcs.get(entity_index)",
       """
        pub(super) fn alloc_trampoline(&mut self, func: TrampolineEntity<T>) -> Trampoline {
            let idx = self.trampolines.alloc(func);
            Trampoline::from_inner(self.inner.wrap_stored(idx))
        }
       """,
       "let entity_index = self.inner.unwrap_stored(func.as_inner()); self.trampolines.get(entity_index)")
    at(FUNC, """
        impl ArenaIndex for FuncIdx {
            fn into_usize(self) -> usize { self.0.get().wrapping_sub(1) as usize }
            fn from_usize(index: usize) -> Self {
                index.try_into().ok().map(|index: u32| index.wrapping_add(1))
                    .and_then(NonZeroU32::new).map(Self)
                    .unwrap_or_else(|| panic!("out of bounds func index {index}"))
            }
        }
    """, """
        impl<T> Clone for TrampolineEntity<T> {
            fn clone(&self) -> Self { Self { closure: self.closure.clone(), } }
        }
    """, """
        pub fn new(signature: DedupFuncType, body: CompiledFunc, instance: Instance) -> Self {
            Self { ty: signature, body, instance, }
        }
    """)
    at(LINKER, """
        let externals = module.imports().map(|import| self.process_import(&mut context, import))
            .collect::<Result<Vec<Extern>, Error>>()?;
        module.instantiate(context, externals)
    """, """
        let trampoline = ctx.as_context_mut().store.alloc_trampoline(host_func.trampoline().clone());
        let ty_dedup = host_func.ty_dedup();
        let entity = HostFuncEntity::new(*ty_dedup, trampoline);
        let func = ctx.as_context_mut().store.inner.alloc_func(FuncEntity::Host(entity));
        Some(func)
    """)
    at(INSTANTIATE, """
        let handle = context.as_context_mut().store.inner.alloc_instance();
        let mut builder = InstanceEntity::build(self);
        self.extract_imports(&context, &mut builder, externals)?;
        self.extract_functions(&mut context, &mut builder, handle);
    """, """
        let (import, external) = match (imports.next(), externals.next()) {
            (Some(import), Some(external)) => (import, external),
            (None, None) => break,
            (Some(_), None) | (None, Some(_)) => {
                return Err(InstantiationError::ImportsExternalsLenMismatch)
            }
        };
    """, """
        if &actual_signature != expected_signature {
            return Err(InstantiationError::SignatureMismatch {
                actual: actual_signature, expected: expected_signature.clone(),
            });
        }
        builder.push_func(func);
    """, """
        for (func_type, func_body) in self.internal_funcs() {
            let wasm_func = WasmFuncEntity::new(func_type, func_body, handle);
            let func = context.as_context_mut().store.inner.alloc_func(wasm_func.into());
            builder.push_func(func);
        }
    """, """
        export::ExternIdx::Func(func_index) => {
            let func_index = func_index.into_u32();
            let func = builder.get_func(func_index);
            Extern::Func(func)
        }
    """)
    at(MODULE, """
        let funcs = &self.funcs[len_imported..];
        let compiled_funcs = &self.compiled_funcs[..];
        assert_eq!(funcs.len(), compiled_funcs.len());
        InternalFuncsIter { iter: funcs.iter().zip(compiled_funcs), }
    """)
    at(PRE, """
        pub fn ensure_no_start(
            self, mut context: impl AsContextMut,
        ) -> Result<Instance, InstantiationError> {
            if let Some(index) = self.start_fn() {
                return Err(InstantiationError::FoundStartFn { index });
            }
            context.as_context_mut().store.inner.initialize_instance(self.handle, self.builder.finish());
            Ok(self.handle)
        }
    """)
    at(BUILDER,
       "fn push_func(&mut self, func: Func) { self.funcs.push(func); }",
       "funcs: self.funcs.into(),")
    at(INSTANCE,
       "fn get_func(&self, index: u32) -> Option<Func> { self.funcs.get(index as usize).copied() }",
       "fn get_func(&self, store: impl AsContext, name: &str) -> Option<Func> { self.get_export(store, name)?.into_func() }")
    at(CODE_MAP,
       "instrs: vec![Instruction::Unreachable],",
       """
        let header_index = self.headers.len();
        self.headers.push(FuncHeader::uninit());
        CompiledFunc::from_usize(header_index)
       """, """
        let start = self.instrs.len();
        self.instrs.extend(instrs);
        let iref = InstructionsRef::new(start);
        self.headers[func.into_usize()] = FuncHeader::new(iref, len_locals, local_stack_height);
       """,
       "InstructionPtr::new(self.instrs[iref.to_usize()..].as_ptr())",
       "self.ptr = unsafe { self.ptr.add(delta) };")
    at(BODY_BUILDER,
       "engine.init_func(func, len_locals, local_stack_height, self.insts.drain(..));")
    at(STACK, """
        let header = code_map.header(wasm_func.func_body());
        self.values.prepare_wasm_call(header)?;
        let ip = code_map.instr_ptr(header.iref());
        let instance = wasm_func.instance();
        self.frames.init(ip, instance);
    """)
    at(FRAMES, """
        self.reset();
        self.frames.push(FuncFrame::new(ip, instance));
    """,
       "fn new(ip: InstructionPtr, instance: &Instance) -> Self { Self { ip, instance: *instance, } }")
    at(EXECUTOR, """
        fn visit_call(&mut self, func_index: FuncIdx) -> Result<CallOutcome, TrapCode> {
            let callee = self.cache.get_func(self.ctx, func_index);
            self.call_func(1, &callee, CallKind::Nested)
        }
    """, """
        self.next_instr_at(skip);
        self.sync_stack_ptr();
        if matches!(kind, CallKind::Nested) {
            self.call_stack.push(FuncFrame::new(self.ip, self.cache.instance()))?;
        }
    """, """
        let frame = call_stack.pop().expect("must have frame on the call stack");
        let sp = value_stack.stack_ptr();
        let ip = frame.ip();
    """)
    at(CACHE, """
        let func = ctx.resolve_instance(self.instance()).get_func(index.to_u32())
    """)
    at(ENGINE, """
        let mut cache = self.stack.frames.peek().map(FuncFrame::instance).map(InstanceCache::from)
            .expect("must have frame on the call stack");
    """)
    return {path: sha256 for path, (_, sha256) in files.items()}, excerpts


def verified_prefix(args, revision):
    report_path = args.prefix / "native-dispatch-x2.json"
    report = json.loads(report_path.read_bytes())
    prefix = report["ledger_version_prefix"]
    fixture = report["artifact"]
    if (report["host_revision"] != revision or fixture["sha256"] != ARTIFACT_SHA256 or
        prefix["artifact_sha256"] != ARTIFACT_SHA256 or
        prefix["observed_instructions"] != [["ConsumeFuel", 69], ["Call", 0], ["Return", 0, 1]]):
        raise ValueError("expected the checked Protocol 30 x/2 fixture prefix")
    wasm = args.prefix / fixture["wasm_file"]
    artifact = args.prefix / fixture["file"]
    lock = args.prefix / "compiled-prefix/runner/Cargo.lock"
    for file, expected in ((wasm, ARTIFACT_SHA256), (artifact, fixture["lean_sha256"]),
                           (lock, prefix["probe_lock_sha256"])):
        if digest((file).read_bytes()) != expected:
            raise ValueError(f"audited x/2 prefix input changed: {file}")
    return report_path, wasm, artifact, lock


def native_probe(args, package, wasm, lock, output):
    probe_root = output / "native-probe"
    probe_root.mkdir()
    subprocess.run(["tar", "-xf", str(args.engine.resolve()), "-C", str(probe_root)], check=True)
    engine = probe_root / package
    for path, code in ACCESSORS.items():
        with (engine / path).open("a") as stream:
            stream.write(code)
    shutil.copyfile(PROBE, engine / "src/native_x2_address_probe.rs")
    runner = probe_root / "runner"
    (runner / "src").mkdir(parents=True)
    shutil.copyfile(wasm, runner / "contract.wasm")
    shutil.copyfile(lock, runner / "Cargo.lock")
    (runner / "src/main.rs").write_text(RUNNER)
    (runner / "Cargo.toml").write_text(
        '[package]\nname = "soroban_x2_compiled_prefix"\nversion = "0.0.0"\nedition = "2021"\n'
        f'[dependencies]\nsoroban-wasmi = {{ path = "../{package}" }}\n',
    )
    run = subprocess.run(
        ["cargo", "run", "--locked", "--offline", "--quiet"], cwd=runner, check=True,
        stdout=subprocess.PIPE, text=True,
    )
    records = json.loads(run.stdout)
    if records != [[0, 0, 1, 0, 0, 1, 2, 3], [1, 2, 3, 1, 1, 4, 5, 6]]:
        raise ValueError(f"unexpected native x/2 addresses: {records}")
    (probe_root / "observed.json").write_text(json.dumps(records, indent=2) + "\n")
    return records


def check(args):
    output = args.output.resolve()
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty evidence directory: {output}")
    inventory = json.loads((ROOT / "coverage/protocol-30.json").read_bytes())
    lock = verify_lock(args.host, inventory)
    revision = inventory["host_revision"]
    versions = [(p["version"], p.get("checksum")) for p in tomllib.loads(lock.decode())["package"]
                if p["name"] == ARENA]
    if versions != [(ARENA_VERSION, ARENA_SHA256)]:
        raise ValueError("pinned Wasmi arena dependency changed")
    source_hashes, excerpts = sources(args, inventory)
    prefix_report, wasm, artifact, probe_lock = verified_prefix(args, revision)

    machine = output / "wasmi-call"
    subprocess.run([
        sys.executable, str(ROOT / "scripts/test_native_wasmi_host_call.py"),
        "--host", str(args.host.resolve()), "--engine", str(args.engine.resolve()),
        "--crate", str(args.crate.resolve()), "--output", str(machine),
    ], check=True)
    proof = output / "proof"
    target = proof / "NativeDispatchX2/WasmiAddress.lean"
    target.parent.mkdir(parents=True)
    shutil.copyfile(SOURCE, target)
    dest = target.with_name("ArtifactBytes.lean")
    shutil.copyfile(artifact, dest)
    expected_audits = [f"#audit_soroban_theorem {name}" for name in THEOREMS] + [
        f"#audit_soroban_artifact_theorem {ARTIFACT} for NativeDispatchX2.ArtifactBytes.bytes",
    ]
    if [line for line in target.read_text().splitlines() if line.startswith("#audit_soroban_")] != expected_audits:
        raise ValueError("unexpected Wasmi address theorem audit list")
    env = {**os.environ, "LEAN_PATH": os.pathsep.join(str(p) for p in (proof, machine / "proof"))}
    for file in (dest, target):
        subprocess.run([
            "lake", "env", "lean", f"--root={proof}", "-o", str(file.with_suffix(".olean")), str(file),
        ], cwd=ROOT, env=env, check=True)
    package = f"soroban-wasmi-{inventory['wasmi']}"
    records = native_probe(args, package, wasm, probe_lock, output)
    result = output / "native-dispatch-x2-wasmi-address.json"
    result.write_text(json.dumps({
        "scope": "pinned-x/2-Wasmi-instantiation-index-ownership-and-call-address",
        "host_revision": revision,
        "protocol": inventory["protocol"],
        "engine_archive_sha256": ENGINE_SHA256,
        "arena_archive_sha256": ARENA_SHA256,
        "host_lock_sha256": digest(lock),
        "prefix_report_sha256": digest((prefix_report).read_bytes()),
        "artifact_sha256": ARTIFACT_SHA256,
        "machine_report_sha256": digest((machine / "native-wasmi-host-call.json").read_bytes()),
        "proof_source_sha256": digest((target).read_bytes()),
        "upstream_sources_sha256": source_hashes,
        "source_excerpts": excerpts,
        "checked_theorems": [*THEOREMS, ARTIFACT],
        "native_probe": {
            "source_sha256": digest((PROBE).read_bytes()),
            "lock_sha256": digest((probe_lock).read_bytes()),
            "observation_accessors_sha256": {file: digest(code.encode()) for file, code in ACCESSORS.items()},
            "columns": ["instance_slot", "import_func_slot", "export_func_slot", "trampoline_slot",
                        "compiled_header", "entry_word", "call_word", "successor_word"],
            "records": records,
            "checks": ["registered and allocated trampolines share an Arc",
                       "typed callee receives the instance exporting the invoked run handle"],
        },
        "boundaries": [
            "Source-audited projection assumes admitted instance allocation, representable indexes, and the identified typed linker definition.",
            "StoreIdx checking is within supplied distinct owner identifiers. Global counter wrap and allocator failures are outside.",
            "The code map proof uses instruction indices and a previous native compiled-body observation. Pointer validity and the low-level Arc implementation are outside.",
            "The native probe uses the exact fixture with a typed synthetic callback. Soroban dispatcher behavior is checked by the separate shared-Host call theorem.",
        ],
    }, indent=2) + "\n")
    print(result)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prefix", type=Path, required=True, help="checked x/2 compiled-prefix evidence")
    parser.add_argument("--host", type=Path, required=True)
    parser.add_argument("--engine", type=Path, required=True, help="pinned soroban-wasmi archive")
    parser.add_argument("--crate", type=Path, required=True, help="pinned wasmi_core archive")
    parser.add_argument("--arena", type=Path, required=True, help="pinned wasmi_arena archive")
    parser.add_argument("--output", type=Path, required=True)
    try:
        check(parser.parse_args())
    except (KeyError, OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native Wasmi x/2 address audit failed: {error}\n")
