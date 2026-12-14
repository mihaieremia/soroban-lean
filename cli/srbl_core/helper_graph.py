"""Endpoint dependency slices from the pinned, unscoped native Charon artifact.

An extracted node is an available LLBC body, never proof of its semantics.
Edges are potential dependencies, not an execution trace. In particular closure
dictionaries can be passed to an opaque callee that may not invoke them.
"""
import hashlib
import json
from pathlib import Path

from .evidence import fingerprint
from . import diverging_calls
from .execution import CheckError, require
from .scan import scan_dispatchers, scan_dispatched_roots


def _walk(value):
    stack = [value]
    while stack:
        item = stack.pop()
        if isinstance(item, dict):
            yield item
            stack.extend(item.values())
        elif isinstance(item, list):
            stack.extend(item)


def _load(project, locations=("native",)):
    choices = []
    for attempt in project.get("attempts", []):
        argv = attempt.get("flags", {}).get("charon", [])
        if (attempt.get("mode") != "native" or "--dest-file" not in argv
                or any(arg.split("=")[0].startswith("--start-from") for arg in argv)
                or not any(s["stage"] == "charon" and s["status"] == "passed" for s in attempt["stages"])):
            continue
        choices.append((Path(argv[argv.index("--dest-file") + 1]), attempt.get("artifacts", {}).get("contract.llbc")))
    require(len(choices) == 1, "missing or ambiguous full native Charon inventory")
    path, pin = choices[0]
    require(pin, "missing LLBC digest")
    folder = Path(project["wasm"]["path"]).resolve().parent
    require(any(path.resolve() == folder / where / "contract.llbc" for where in locations),
            "unexpected native LLBC location")
    raw = path.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == pin, "native LLBC digest mismatch")
    diverging_calls.recorded(path)
    data = json.loads(raw)["translated"]
    options = data.get("options", {})
    require(not any(value for name, value in options.items() if name.startswith("start_from")),
            "scoped Charon inventory")
    return _Inventory(data), pin


def _ident(value):
    return type(value) is int and value >= 0


def _index(rows):
    by_id = {}
    for item in filter(None, rows):
        key = item["def_id"]
        require(_ident(key) and key not in by_id, "duplicate or invalid declaration ID")
        by_id[key] = item
    return by_id


class _Inventory:
    def __init__(self, data):
        self.data = data
        self.bodies = _index(data["fun_decls"])
        self.impls = _index(data["trait_impls"])
        self.closure_types = {k: t for k, t in _index(data.get("type_decls", [])).items()
                              if isinstance(t.get("src"), dict) and "Closure" in t["src"]}
        # LLBC deduplicates trait refs across the whole crate. Type and span
        # tables reuse the same integer IDs, so index only TraitRef records.
        self.refs = {}
        for node in _walk(data):
            value = node.get("Value")
            if (isinstance(value, list) and len(value) == 2 and isinstance(value[1], dict)
                    and "trait_decl_ref" in value[1] and "kind" in value[1]):
                require(_ident(value[0]) and value[0] not in self.refs, "invalid trait reference ID")
                self.refs[value[0]] = value[1]
        files = {f["id"]: f["name"].get("Local") for f in data["files"] if f}
        self.functions = {}
        self.cache = {}
        for i, fn in self.bodies.items():
            meta = fn["item_meta"]
            names = [name["Ident"][0] for name in meta["name"] if "Ident" in name]
            span = meta["span"].get("Untagged", {}).get("data", {})
            available = isinstance(fn["body"], dict) and "Structured" in fn["body"]
            self.functions[i] = dict(id=i, name=names[-1] if names else None, path="::".join(names),
                local=meta["is_local"], file=files.get(span.get("file_id")), line=span.get("beg", {}).get("line"),
                span={key: span.get(key) for key in ("beg", "end")}, body_available=available)

    def reference(self, ref):
        if "Deduplicated" in ref:
            ref = self.refs.get(ref["Deduplicated"], {})
        elif "Value" in ref:
            ref = ref["Value"][1]
        return ref

    def implementation(self, ref):
        ref = self.reference(ref)
        kind = ref.get("kind")
        if isinstance(kind, dict) and "TraitImpl" in kind:
            impl = self.impls.get(kind["TraitImpl"]["id"])
            if impl and impl["impl_trait"]["id"] == ref["trait_decl_ref"]["id"]:
                return impl
        return None

    def node(self, i):
        if i not in self.cache:
            self.cache[i] = self._extract(i)
        return self.cache[i]

    def _extract(self, i):
        if i not in self.functions:
            return dict(id=i, path=None, file=None, line=None, local=None, body_available=False,
                        calls=[], closures=[], captures=[], candidates=[], drops=[], unresolved_calls=0,
                        disposition="missing", issues=["missing function declaration"])
        fn = self.functions[i]
        raw = self.bodies[i]
        calls, closures, candidates, drops = set(), set(), set(), set()
        issues, captures = [], []

        def target(kind, edges):
            if isinstance(kind, dict) and _ident(kind.get("Fun")):
                edges.add(kind["Fun"])
                return
            if isinstance(kind, dict) and "Trait" in kind:
                ref, index = kind["Trait"]
                impl = self.implementation(ref)
                if impl and _ident(index) and index < len(impl["methods"]):
                    method = impl["methods"][index]
                    if method and _ident(method["skip_binder"]["id"]):
                        edges.add(method["skip_binder"]["id"])
                        return
                issues.append("unresolved trait method")
            else:
                issues.append("dynamic or unsupported dispatch")

        available = fn["body_available"]
        if available:
            for part in _walk(raw["body"]):
                if "Aggregate" in part:
                    # Construction of the closure is observable in LLBC even if
                    # the downstream call site only exposes a generic F bound.
                    aggregate, operands = part["Aggregate"]
                    if isinstance(aggregate, dict) and "Adt" in aggregate:
                        ty = aggregate["Adt"][0]["id"]
                        if ty in self.closure_types:
                            declaration = self.closure_types[ty]
                            info = declaration["src"]["Closure"]["info"]
                            target_id = (info.get("closure_body") or {}).get("id")
                            shape = declaration["kind"]
                            fields = shape.get("Struct") if isinstance(shape, dict) else None
                            if not _ident(target_id):
                                issues.append("missing closure body")
                            else:
                                closures.add(target_id)
                            if fields is None or len(fields) != len(operands):
                                issues.append("missing or inconsistent closure layout")
                            captures.append(dict(type_id=ty, function=target_id, kind=info["kind"],
                                arity=len(operands), layout_sha256=fingerprint(shape),
                                operands_sha256=fingerprint(operands)))
                if "Call" in part:
                    target(part["Call"]["call"]["func"].get("Regular", {}).get("kind"), calls)
                if "Drop" in part and part["Drop"].get("fn_ptr"):
                    target(part["Drop"]["fn_ptr"].get("kind"), drops)
                if "FnDef" in part:
                    pointer = part["FnDef"]
                    target(pointer.get("skip_binder", pointer).get("kind"), candidates)
                if "Global" in part:
                    issues.append("global initializer dependency")
                for ref in part.get("trait_refs", []):
                    impl = self.implementation(ref["skip_binder"])
                    if impl is None:
                        # Charon emits an explicit no-op destruction dictionary
                        # for values with trivial drop glue.
                        kind = self.reference(ref["skip_binder"]).get("kind")
                        if (isinstance(kind, dict) and
                                kind.get("BuiltinOrAuto", {}).get("builtin_data") == "NoopDestruct"):
                            continue
                        issues.append("unresolved trait dictionary")
                        continue
                    edges = closures if "Closure" in impl.get("src", {}) else candidates
                    for method in impl["methods"]:
                        if not method or not _ident(method["skip_binder"]["id"]):
                            issues.append("missing trait implementation method")
                        else:
                            edges.add(method["skip_binder"]["id"])
        if not available:
            status = "opaque_local" if fn["local"] else "opaque_external"
        elif issues:
            status = "unresolved_dispatch"
        else:
            status = "extracted" if fn["local"] else "external_extracted"
        return dict(fn, calls=sorted(calls), closures=sorted(closures), captures=captures, candidates=sorted(candidates),
                    drops=sorted(drops), unresolved_calls=len(issues), issues=sorted(set(issues)),
                    body_sha256=fingerprint(raw["body"]) if available else None, disposition=status)


def _report(endpoint, pin, issues, root=None, nodes=()):
    row = dict(endpoint=endpoint, root=root, nodes=list(nodes), llbc_sha256=pin,
               unresolved=sorted(set(issues)), status="open" if issues else "resolved")
    return dict(row, sha256=fingerprint(row))


def _endpoint(key, ep, inventory, pin):
    rows = list(inventory.functions.values())
    dispatchers = scan_dispatchers(ep["name"], rows)
    require(len(dispatchers) == 1, "missing or ambiguous dispatcher")
    dispatcher = inventory.node(dispatchers[0]["id"])
    roots = scan_dispatched_roots(ep["name"], [dispatcher if r["id"] == dispatcher["id"] else r for r in rows])
    require(len(roots) == 1 and roots[0]["local"], "missing or ambiguous local dispatcher target")
    root = roots[0]
    expected = [{k: root[k] for k in ("path", "file", "line", "local", "body_available")}]
    require(ep.get("generated_roots") == expected, "dispatcher target differs from scan")
    pending, visited, issues = [root["id"]], {}, []
    while pending:
        i = pending.pop()
        if i in visited:
            continue
        node = inventory.node(i)
        visited[i] = node
        if node["disposition"] not in ("extracted", "external_extracted"):
            detail = ", ".join(node["issues"]) or node["disposition"]
            issues.append(f"{i} {node['path']}: {detail}")
        for edge in ("calls", "closures", "candidates", "drops"):
            pending.extend(node[edge])
    # Do not present every supplied Env trait method as an actual host call.
    # All candidates still participate in the conservative unresolved list.
    direct, pending = set(), [root["id"]]
    while pending:
        i = pending.pop()
        if i not in direct:
            direct.add(i)
            pending.extend(visited[i]["calls"])
            pending.extend(visited[i]["drops"])
    nodes = (dict(visited[i], via="static" if i in direct else "potential") for i in sorted(visited))
    return _report(key, pin, issues, root["id"], nodes)


def graph(scan):
    """Include every ABI endpoint, even if extraction failed or its artifact vanished."""
    output = {}
    errors = (CheckError, KeyError, TypeError, ValueError, IndexError, AttributeError, OSError, RecursionError)
    for package, project in scan["packages"].items():
        try:
            inventory, pin = _load(project)
        except errors as error:
            reason = str(error) if isinstance(error, CheckError) else "unavailable native Charon inventory"
            inventory, pin = None, None
        for ep in project["endpoints"]:
            key = package + "::" + ep["name"]
            if key in output:
                output[key] = _report(key, pin, ["duplicate endpoint"])
            elif inventory is None:
                output[key] = _report(key, pin, [reason])
            else:
                try:
                    output[key] = _endpoint(key, ep, inventory, pin)
                except errors as error:
                    why = str(error) if isinstance(error, CheckError) else "malformed native Charon dependencies"
                    output[key] = _report(key, pin, [why])
    return output
