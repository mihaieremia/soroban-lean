"""Rebuild one project and check its Lean adapters against freshly generated typed drafts."""
from argparse import Namespace
import hashlib
import json
import os
from pathlib import Path
import re
from string import Template
import subprocess

from .demo import new_run, offline
from .evidence import fingerprint
from .execution import CheckError, digest, lean_inputs, require, run, write_json
from .goals import unique_object
from .lean import statement_hashes, theorem_commands
from .manifest import IDENT, MANIFEST, load, project_path, shape, string
from .planning import plan
from .scan import scan_workspace
from .verify import verify

AUTO = {"format": "srbl-storage-auto-v1"}


def configure(sub):
    sub.add_argument("--manifest", type=Path, default=Path(MANIFEST))
    group = sub.add_mutually_exclusive_group(required=True)
    group.add_argument("--bridge", type=Path, help="Project Lean bridge configuration")
    group.add_argument("--auto", action="store_true", help="Derive the persistent u32 bridge from extraction")
    sub.add_argument("--out", type=Path, required=True)


def read(path):
    return json.loads(path.read_text(), object_pairs_hook=unique_object)


def identifier(name, *, simple=False):
    require(string(name) and IDENT.fullmatch(name) and (not simple or "." not in name),
            f"invalid Lean name {name!r}")
    return name


def configuration(path):
    data = read(path)
    if data == AUTO:
        return data
    shape(data, ("format", "module", "proof", "requirements", "drafts"), "stateful bridge")
    require(data["format"] == "srbl-stateful-bridge-v1", "unknown bridge format")
    identifier(data["module"], simple=True)
    require(isinstance(data["drafts"], list) and data["drafts"], "expected draft bindings")
    for item in data["drafts"]:
        shape(item, ("template", "alias", "theorem", "adapters"), "draft binding")
        require(string(item["template"]) and isinstance(item["adapters"], dict) and item["adapters"],
                "expected template and adapters")
        identifier(item["alias"], simple=True)
        identifier(item["theorem"])
        for adapter in item["adapters"].values():
            identifier(adapter)
    for field in ("alias", "theorem"):
        require(len({item[field] for item in data["drafts"]}) == len(data["drafts"]), f"duplicate {field}")
    return data


def automatic_config(planned):
    drafts = planned["typed_drafts"]
    require([d["template"] for d in drafts] == ["read-after-write", "typed-slot"],
            "automatic storage requires one persistent u32 getter/setter and optionally one announcement")
    roles = set(drafts[1]["source"])
    require(set(drafts[0]["source"]) == {"read", "write"} and
            roles in ({"read", "write"}, {"read", "write", "announce"}) and
            all(drafts[0]["source"][k] == drafts[1]["source"][k] for k in ("read", "write")),
            "inconsistent automatic storage roles")
    return dict(module="SrblStorageDrafts", drafts=[
        dict(template=d["template"], alias=alias, theorem="SrblStorage." + theorem,
             adapters={role: "SrblStorage." + role for role in d["source"]})
        for d, (alias, theorem) in zip(drafts, (("SrblReadBack", "readBack"), ("SrblTypedSlot", "typedSlot")))])


def extracted_bindings(rows, functions, funs):
    """Only unambiguous extracted names and one short symbol enter the proof template."""
    namespace = re.findall(r"^namespace (\w+)$", funs, re.M)
    symbols = re.findall(
        r'^def (\w+) : Result soroban_sdk_aeneas_shim\.Symbol :=\s*'
        r'soroban_sdk_aeneas_shim\.Symbol\.short \(toStr "([a-zA-Z0-9_]{1,9})"\)$', funs, re.M)
    require(len(namespace) == len(symbols) == 1, "expected a single namespace and fixed short symbol in Funs")
    symbol_def, symbol = symbols[0]
    key = identifier(namespace[0] + "." + symbol_def)
    index = {f["id"]: f for f in functions}
    require(len(index) == len(functions), "duplicate extracted function identifier")
    roles = rows[1]["bindings"]
    values = dict(symbol=symbol, symbol_name=symbol_def,
                  setter=identifier(roles["write"]["endpoint"], simple=True), extra="")
    for role, binding in roles.items():
        root = values[role] = identifier(binding["root"])
        targets = [f for f in functions if f["local"] and f["lean_candidates"] == [root]]
        require(len(targets) == 1, f"ambiguous extracted {role} root")
        target = targets[0]
        if role != "read":
            require(len(target["calls"]) == 1 and not target["unresolved_calls"],
                    f"expected one extracted stateful core for {role}")
            target = index.get(target["calls"][0])
            require(target and target["local"] and len(target["lean_candidates"]) == 1,
                    f"missing extracted {role} core")
            values[role + "Core"] = identifier(target["lean_candidates"][0])
        pending, seen, defs = [target["id"]], set(), []
        while pending:
            fid = pending.pop()
            if fid in seen:
                continue
            seen.add(fid)
            require(fid in index, f"missing {role} callee")
            callee = index[fid]
            if not callee["local"]:
                continue
            require(callee["body_available"] and not callee["unresolved_calls"] and
                    len(callee["lean_candidates"]) == 1, f"unsupported {role} call graph")
            defs.append(identifier(callee["lean_candidates"][0]))
            pending.extend(callee["calls"])
        values[role + "Defs"] = ", ".join([*defs, key])
    if "announce" in roles:
        values["extra"] = "Address announce "
    return values


def check_native_symbol(scanned, bindings):
    """Reject drift in the native constant declaration. Its use is a separate obligation."""
    artifacts = {Path(ev["artifact"]) for ep in scanned["endpoints"] for ev in ep["evidence"]
                 if ev["mode"] == "native"}
    require(artifacts, "expected native Lean extraction")
    for path in artifacts:
        text = path.read_text()
        symbols = re.findall(
            r'^def (\w+)\.SYMBOL : Result soroban_sdk\.symbol\.Symbol :=\s*'
            r'soroban_sdk\.symbol\.Symbol\.short \(toStr "([a-zA-Z0-9_]{1,9})"\)$', text, re.M)
        name = bindings["symbol_name"]
        require(symbols == [(name, bindings["symbol"])] and re.search(
            rf"^def {name} : Result soroban_sdk\.symbol\.Symbol := {name}\.SYMBOL$", text, re.M),
            "expected one native short symbol matching the audit constant")


def render_storage(values):
    template = (Path(__file__).parent / "starters/StorageAuto.lean.in").read_text()
    if "announce" not in values:
        template = re.sub(r"-- BEGIN ANNOUNCEMENT\n.*?-- END ANNOUNCEMENT\n", "", template, flags=re.S)
    return Template(template).substitute(values)


def storage_equations(bindings):
    names = ["readModel", "writeModel", "writeStatus", "restored", "endpoints", "frame", "laterRead",
             "succeeds", "denied"]
    if "announce" in bindings:
        names += ["announceModel", "announceStatus", "deniedAnnouncement", "announced", "announcementCell"]
    return ["SrblStorage." + name for name in names]


def bind(config, planned, provenance):
    drafts = planned["typed_drafts"]
    require(len(drafts) == len(config["drafts"]), "bind every generated draft in plan order")
    require([d["property"]["theorem"] for d in planned["requirements"]] ==
            [d["requirement"]["theorem"] for d in drafts if "requirement" in d],
            "some requested requirements did not generate typed drafts")
    rows = []
    for index, (entry, draft) in enumerate(zip(config["drafts"], drafts), 1):
        require(entry["template"] == draft["template"] and entry["adapters"].keys() == draft["source"].keys(),
                f"draft {index} template or roles differ")
        if "requirement" in draft:
            require(entry["theorem"] == draft["requirement"]["theorem"], "wrong attributed theorem")
        params = [p for binder in draft["binders"] for p in binder.split(":")[0].split()]
        bindings = {}
        for role, src in draft["source"].items():
            endpoint = src["abi"]["name"]
            ev = provenance["endpoints"][endpoint]
            require(ev["abi"] == src["abi"] and ev["root"] and ev["kind"] in ("original", "adapted")
                    and all(g == "adapted call graph" or g.startswith(("original: opaque dependency ",
                                                                      "audit: opaque dependency "))
                            for g in ev["obligations"]), f"unresolved native or audit binding for {endpoint}")
            require(role in params and params.count(role) == 1, f"unknown draft binder {role}")
            bindings[role] = dict(endpoint=endpoint, adapter=entry["adapters"][role], position=params.index(role),
                                  root=identifier(ev["root"]), native=src["lean"], kind=ev["kind"],
                                  correspondence_gaps=ev["obligations"])
        rows.append(dict(index=index, template=draft["template"], alias=entry["alias"], theorem=entry["theorem"],
                         endpoints=draft["endpoints"], bindings=bindings, obligations=list(draft["obligations"]),
                         assumptions=draft["assumptions"]))
    return rows


def audit(rows, module, generated):
    """Check role positions on the elaborated proposition, independent of proof tactics."""
    parts = ["open Lean Meta Elab Command"]
    for row in rows:
        theorem = row["theorem"]
        parts.append(f"""
#audit_local_soroban_theorem {theorem}
run_cmd do
  let env ← getEnv
  let some (.thmInfo th) := env.find? `{theorem} | throwError "expected bridge theorem"
  let some origin := env.getModuleIdxFor? `{row['alias']} | throwError "expected generated alias"
  unless env.header.moduleNames[origin.toNat]! == `{generated} do throwError "wrong draft module"
  liftTermElabM do
    forallTelescope th.type fun xs target => do
      for x in xs do
        let ty ← inferType x
        if ← isProp ty then throwError "unexpected proof premise"
        discard <| synthInstance (← mkAppM ``Nonempty #[ty])
      unless target.isAppOf `{row['alias']} do throwError "wrong generated draft"
      let args := target.getAppArgs""")
        for role, binding in row["bindings"].items():
            root, adapter = binding["root"], binding["adapter"]
            parts.append(f"""      unless args[{binding['position']}]!.getAppFn.isConstOf `{adapter} do
        throwError "wrong adapter for {role}"
      let some (.defnInfo body) := env.constants.map₂.find? `{adapter}
        | throwError "expected local adapter for {role}"
      let some idx := env.getModuleIdxFor? `{root} | throwError "missing extracted method"
      unless env.header.moduleNames[idx.toNat]! == `{module}.Funs &&
          body.value.getUsedConstants.contains `{root} do
        throwError "expected direct reference to {root}" """)
        parts.append(f'  logInfo m!"SRBL_STATEFUL_TYPE {theorem} {{(toJson (reprStr th.type)).compress}}"')
    return "\n".join(parts) + "\n#assert_module_standard_axioms\n"


def compile_bridge(out, lean, base, proof, module, config, rows):
    generated = out / (config["module"] + ".lean")
    dependencies = []
    if base is None:
        imports = f"import {module}.Funs\nimport SorobanLeanAeneas.ConcreteWitness\n"
    else:
        base_module = identifier(base.stem, simple=True)
        require(base_module != config["module"] and "SrblStatefulProof" not in (base_module, config["module"]),
                "bridge module names must be distinct")
        imports = f"import {base_module}\n"
        staged = out / base.name
        staged.write_bytes(base.read_bytes())
        dependencies.append(staged)
    source = out / "plan/TypedDrafts.lean.in"
    generated.write_text(imports + "import SorobanLean.ProofAudit\n" + source.read_text()
                         + "".join(f"\nabbrev {r['alias']} := Draft{r['index']}\n" for r in rows))
    checked = out / "SrblStatefulProof.lean"
    checked.write_text(proof.read_text() + "\n\n" + audit(rows, module, config["module"]))
    compiler = ["lake", "env", "lean", "--root", out]
    for path in (*dependencies, generated, checked):
        args = [] if path == checked else ["-o", path.with_suffix(".olean")]
        run([*compiler, *args, path], lean, path.with_suffix(".log"),
            env=dict(os.environ, LEAN_PATH=str(out)), timeout=600)
    types = {}
    for line in checked.with_suffix(".log").read_text().splitlines():
        if line.startswith("SRBL_STATEFUL_TYPE "):
            _, name, value = line.split(" ", 2)
            require(name not in types, "duplicate theorem type")
            types[name] = hashlib.sha256(json.loads(value).encode()).hexdigest()
    require(types.keys() == {r["theorem"] for r in rows}, "missing theorem type")
    return types


def check_bridge(args, out):
    manifest = args.manifest.resolve()
    root, m = load(manifest)
    config = AUTO if getattr(args, "auto", False) else configuration(args.bridge)
    automatic = config == AUTO
    lean = project_path(root, m["lean"])
    base = project_path(root, m["proof"])
    proof = out / "StorageAuto.lean" if automatic else project_path(root, config["proof"])
    requirements = None if config.get("requirements") is None else project_path(root, config["requirements"])
    require("statement_lock" in m and base.suffix == proof.suffix == ".lean",
            "expected a locked v1 manifest and two Lean proofs")
    files = dict(manifest=manifest, base=base, lock=project_path(root, m["statement_lock"]))
    if getattr(args, "bridge", None):
        files["bridge"] = args.bridge
    if not automatic:
        files["proof"] = proof
    if requirements:
        files["requirements"] = requirements
    before = {k: digest(v) for k, v in files.items()}
    verification = out / "verification"
    report = verify(manifest, verification, True, provenance=True)
    require(report["status"] == "passed", report.get("error", "verification failed"))
    prov = read(verification / "provenance.json")
    require(not prov["obligations"], f"incomplete provenance {prov['obligations']}")
    package = prov["package"]
    scan = scan_workspace(Namespace(workspace=project_path(root, m["contract"]).parent, package=[package],
                                    out=out / "scan", timeout=300, adapter=[], soroban_lean=None))
    scanned = scan["packages"][package]
    require(scan["status"] == "completed" and scanned["wasm"]["sha256"] == report["wasm_sha256"],
            "different or incomplete scan artifact")
    plan(Namespace(scan=out / "scan/report.json", out=out / "plan", package=package, requirements=requirements,
                   module=None, rust_inventory=verification / "rust-inventory.json", provider="prompt"))
    planned = read(out / "plan/plan.json")
    if automatic:
        config = automatic_config(planned)
    rows = bind(config, planned, prov)
    scope = "generated propositions on the supplied Lean adapters"
    details = {}
    if automatic:
        require(set(rows[1]["endpoints"]) == set(prov["endpoints"]), "incomplete automatic storage coverage")
        bindings = extracted_bindings(rows, read(verification / "rust-inventory.json"),
                                      (lean / m["module"] / "Funs.lean").read_text())
        check_native_symbol(scanned, bindings)
        equations = storage_equations(bindings)
        proof.write_text(render_storage(bindings) + "\n" + theorem_commands(equations, True) + "\n")
        details["automatic"] = dict(**AUTO, bindings=bindings, proof_sha256=digest(proof))
        scope = "generated persistent u32 adapters with Lean-checked extracted wrapper, core and host-model equations"
    types = compile_bridge(out, lean, None if automatic else base, proof, m["module"], config, rows)
    if automatic:
        require(details["automatic"]["proof_sha256"] == digest(proof), "generated proof changed during checking")
        details["automatic"]["theorem_types"] = statement_hashes(out / "SrblStatefulProof.log", equations)
    require(before == {k: digest(v) for k, v in files.items()} and lean_inputs(lean) == report["lean_inputs_sha256"]
            and all(digest(root / path) == sha for pkg in prov["packages"].values()
                    for path, sha in pkg["sources"].items())
            and digest(root / m["wasm"]) == report["wasm_sha256"], "project changed during checking")
    evidence = read(verification / "evidence.json")
    return dict(package=package, wasm_sha256=report["wasm_sha256"], inputs=before, implementation=prov["fingerprint"],
                models=evidence["models"], lean_inputs=report["lean_inputs_sha256"],
                generated_sha256=digest(out / "plan/TypedDrafts.lean.in"), theorem_types=types,
                endpoints=sorted({ep for row in rows for ep in row["endpoints"]}), drafts=rows,
                assumptions=report["assumptions"], scope=scope, correspondence="open", **details)


def stateful(args):
    offline()
    out = new_run(args.out)
    result = dict(format="srbl-stateful-v1", directory=str(out))
    try:
        checked = check_bridge(args, out)
        result.update(checked, status="checked", exit_code=0, diagnostics=[], sha256=fingerprint(checked))
    except CheckError as error:
        result.update(status="incomplete", exit_code=3, diagnostics=[str(error)])
    except (OSError, KeyError, ValueError, TypeError, subprocess.TimeoutExpired) as error:
        result.update(status="error", exit_code=2, diagnostics=[str(error)])
    write_json(out / "stateful.json", result)
    return result
