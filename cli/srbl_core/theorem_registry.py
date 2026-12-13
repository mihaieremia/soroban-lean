"""Local content-addressed index of audited Lean proofs.

A registry match is a replay candidate only. Do not execute cached Lean or
inherit an implementation verdict from this index. The current generator
and two successful independent Lean runs supply the evidence to publish.
"""
from contextlib import contextmanager
from graphlib import CycleError, TopologicalSorter
import hashlib
import json
from pathlib import Path
import re
import sqlite3

from . import theorem_dependencies as profiles
from .evidence import fingerprint
from .execution import CheckError, digest, require
from .goals import unique_object
from .lean import compare_statements
from .manifest import IDENT, project_path, string, string_list

FORMAT = "srbl-theorem-v1"
_SHA = re.compile("[0-9a-f]{64}")


def dependency_commands(theorems):
    """Trace proof terms through local declarations to the imported constant boundary."""
    if not theorems:
        return ""
    require(all(IDENT.fullmatch(name) for name in theorems), "expected generated theorem identifiers")
    return """
open Lean in
run_cmd do
  let env ← getEnv
  let roots : List Name := [NAMES]
  for root in roots do
    let mut pending := [root]
    let mut seen : NameSet := {}
    let mut externalRefs : NameSet := {}
    let mut edges : NameSet := {}
    while let k :: ks := pending do
      pending := ks
      if seen.contains k then continue
      seen := seen.insert k
      let some info := env.constants.map₂.find? k | throwError "expected local declaration"
      let refs := match info with
        | .thmInfo th => th.value.getUsedConstants
        | .defnInfo d => d.value.getUsedConstants
        | .opaqueInfo d => d.value.getUsedConstants
        | _ => #[]
      for r in info.type.getUsedConstants ++ refs do
        if roots.contains r && r != root then
          edges := edges.insert r
        else if env.constants.map₂.contains r then
          pending := r :: pending
        else
          externalRefs := externalRefs.insert r
    let payload := Json.mkObj [("name", toJson root.toString),
      ("edges", toJson (edges.toList.map Name.toString)),
      ("imports", toJson (externalRefs.toList.map Name.toString))]
    logInfo m!"SRBL_THEOREM_USES {payload.compress}"
""".replace("[NAMES]", "[" + ", ".join("`" + name for name in theorems) + "]")


@contextmanager
def _database(directory, create=False):
    base = Path(directory)
    path = base / "theorems-v1.sqlite"
    require(not base.is_symlink() and not path.is_symlink(), "linked theorem registry")
    if not create and not path.exists():
        yield None
        return
    if create:
        base.mkdir(parents=True, exist_ok=True)
    mode = "rwc" if create else "ro"
    try:
        db = sqlite3.connect(path.resolve().as_uri() + "?mode=" + mode, uri=True, timeout=30)
        try:
            db.execute("PRAGMA trusted_schema = OFF")
            with db:
                if create:
                    db.executescript("""
                    CREATE TABLE IF NOT EXISTS proofs (sha TEXT PRIMARY KEY, source BLOB NOT NULL);
                    CREATE TABLE IF NOT EXISTS entries (
                        id TEXT PRIMARY KEY, subject TEXT NOT NULL, proof TEXT NOT NULL, body TEXT NOT NULL);
                    CREATE INDEX IF NOT EXISTS subjects ON entries(subject);
                    CREATE INDEX IF NOT EXISTS models ON entries(proof);
                    """)
                yield db
        finally:
            db.close()
    except sqlite3.Error as error:
        raise CheckError(f"unreadable theorem registry: {error}") from error


def _pins(mapping):
    require(isinstance(mapping, dict) and all(string(k) and string(v) and _SHA.fullmatch(v)
                                              for k, v in mapping.items()), "invalid theorem digest mapping")
    return mapping


def _subject(profile, name, statement, category, assumptions, dependencies, imports):
    require(string(category) and string(name) and string(statement) and _SHA.fullmatch(statement),
            "invalid theorem subject")
    require(string_list(assumptions), "missing theorem assumptions")
    return dict(format=FORMAT, profile=profiles.profile(**profile), name=name, category=category,
                statement_sha256=statement, assumptions=sorted(set(assumptions)),
                dependencies=_pins(dependencies), imports=_pins(imports))


def _read(db, key):
    record = db.execute("SELECT body FROM entries WHERE id=?", (key,)).fetchone()
    require(record, "missing theorem dependency " + key)
    row = json.loads(record[0], object_pairs_hook=unique_object)
    require(fingerprint(row) == key and row["format"] == FORMAT, "theorem registry identity changed")
    source = db.execute("SELECT source FROM proofs WHERE sha=?", (row["proof_sha256"],)).fetchone()
    require(source and hashlib.sha256(source[0]).hexdigest() == row["proof_sha256"],
            "theorem source missing or changed")
    return row


def snapshot(directory, entries):
    """Expand pinned dependencies into the graph accepted by profiles.invalidate."""
    with _database(directory) as db:
        return _closure(db, entries)


def _closure(db, entries):
    pending, graph = list(_pins(entries).items()), {}
    while pending:
        name, key = pending.pop()
        if name in graph:
            require(graph[name]["id"] == key, f"conflicting theorem dependencies for {name}")
            continue
        require(db is not None, "missing theorem registry")
        row = _read(db, key)
        require(name == row["name"], "mismatched theorem dependency")
        dependencies = {**row["dependencies"], **row["local_dependencies"]}
        pending.extend(dependencies.items())
        graph[name] = dict(row, id=key, dependencies=sorted(dependencies))
    require(not profiles.invalidate(graph, graph), "unresolved theorem dependency graph")
    return graph


def theorem_uses(log, statements):
    """Read the exact declaration edges and imported constants from Lean log text."""
    graph = {}
    for line in log.splitlines():
        match = re.match(r"^(?:.*: info: )?SRBL_THEOREM_USES (\{.*\})$", line)
        if not match:
            continue
        row = json.loads(match[1], object_pairs_hook=unique_object)
        require(isinstance(row, dict) and row.keys() == {"name", "edges", "imports"}
                and string(row["name"]) and row["name"] not in graph
                and string_list(row["edges"]) and set(row["edges"]) <= statements.keys()
                and string_list(row["imports"]), "invalid theorem dependency evidence")
        graph[row["name"]] = dict(edges=sorted(row["edges"]), imports=sorted(row["imports"]))
    require(graph.keys() == statements.keys(), "missing theorem dependency evidence")
    return graph


def _audited(source, replay_source, log, replay_log, statements):
    require(_pins(statements), "cannot index empty theorem set")
    require(not source.samefile(replay_source) and not log.samefile(replay_log), "expected independent replay")
    raw = source.read_bytes()
    require(raw == replay_source.read_bytes(), "theorem replay source changed")
    commands = {line.strip() for line in raw.decode().splitlines()}
    require("#assert_module_standard_axioms" in commands, "missing module axiom audit")
    for name in statements:
        for directive in ("#audit_local_soroban_theorem", "#emit_soroban_theorem_type"):
            require(f"{directive} {name}" in commands, f"missing {directive} for {name}")
    references = []
    for path in (log, replay_log):
        text = path.read_text()
        require(" declarations audited; axioms used:" in text and
                not re.search(r"(?:^|\s)error(?:\([^)]*\))?:|declaration uses .sorry.", text, re.M),
                "failed or unaudited Lean run")
        compare_statements(path, statements, statements)
        if b"SRBL_THEOREM_USES" in raw:
            references.append(theorem_uses(text, statements))
    if references:
        require(references[0] == references[1], "theorem dependencies changed during replay")
    return raw, dict(initial_sha256=digest(log), replay_sha256=digest(replay_log)), (
        references[0] if references else {})


def publish(directory, profile, source, replay_source, log, replay_log, statements, *,
            assumptions, dependencies, category="contract-types", imports=None):
    """Index the whole checked module atomically. Each entry retains its own type pin."""
    raw, evidence, uses = _audited(source, replay_source, log, replay_log, statements)
    proof = hashlib.sha256(raw).hexdigest()
    ids = {}
    try:
        order = list(TopologicalSorter({k: uses.get(k, {}).get("edges", [])
                                        for k in sorted(statements)}).static_order())
    except CycleError as error:
        raise CheckError("cyclic theorem references") from error
    with _database(directory, create=True) as db:
        graph = _closure(db, dependencies)
        require(not graph.keys() & statements.keys(), "theorem cannot depend on itself")
        inherited = sorted({a for row in graph.values() for a in row["assumptions"]})
        db.execute("INSERT OR IGNORE INTO proofs VALUES (?,?)", (proof, raw))
        for name in order:
            refs = uses.get(name, {})
            subject = _subject(profile, name, statements[name], category, assumptions, dependencies,
                               {} if imports is None else imports)
            row = dict(subject, proof_sha256=proof, inherited_assumptions=inherited,
                       local_dependencies={k: ids[k] for k in refs.get("edges", [])},
                       imported_constants=refs.get("imports"), evidence=evidence,
                       replay="required", source_correspondence="open",
                       sdk_correspondence="open", host_correspondence="open")
            key = fingerprint(row)
            db.execute("INSERT OR IGNORE INTO entries VALUES (?,?,?,?)",
                       (key, fingerprint(subject), proof, json.dumps(row, sort_keys=True)))
            require(_read(db, key) == row, "conflicting theorem entry")
            ids[name] = key
    return ids


def lookup(directory, profile, name, statement_sha256, *, assumptions, dependencies,
           category="contract-types", imports=None):
    """Find prior candidate IDs, with a fully resolved closure. Never import verdicts."""
    subject = _subject(profile, name, statement_sha256, category, assumptions, dependencies,
                       {} if imports is None else imports)
    with _database(directory) as db:
        if db is None:
            return []
        rows = []
        for key, in db.execute("SELECT id FROM entries WHERE subject=? ORDER BY id", (fingerprint(subject),)):
            row = _read(db, key)
            require(all(row[k] == v for k, v in subject.items()), "theorem index mismatch")
            _closure(db, {name: key})
            rows.append(dict(row, id=key))
        return rows


def model_pins(directory, source, lean_toolchain, imports, assumptions):
    """Retrieve replay locks from identical generated model bytes across contracts.

    Only the generated model is portable here. Neither a Rust binding nor SDK
    correspondence can be transferred by matching these hashes.
    """
    proof = hashlib.sha256(source).hexdigest()
    pins = {}
    with _database(directory) as db:
        if db is None:
            return pins
        for key, in db.execute("SELECT id FROM entries WHERE proof=?", (proof,)):
            row = _read(db, key)
            require(row["proof_sha256"] == proof, "model index mismatch")
            if (row["category"] == "contract-types" and not row["dependencies"]
                    and row["profile"]["lean_toolchain"] == lean_toolchain
                    and row["imports"] == imports and row["assumptions"] == sorted(set(assumptions))):
                require(pins.setdefault(row["name"], row["statement_sha256"]) == row["statement_sha256"],
                        "conflicting cached model statements")
    return pins


def register_codec(library, registry, macro, replay, replay_dir, sdk_version, *,
                   workspace=None, capture_dir=None):
    """Pair a captured Rust implementation with *model-only* codec evidence."""
    result = dict(status="open", entries={}, rechecked=[], diagnostics=[], sdk_correspondence="open",
                  source_correspondence="open", host_correspondence="open")
    try:
        require(macro.get("status") == "captured", "missing macro capture")
        from .macro_resolution import fingerprint as macro_fingerprint
        identity = macro_fingerprint({k: v for k, v in macro.items() if k != "sha256"})
        require(identity == macro["sha256"], "macro evidence changed")
        require(macro["sdk_version"] == sdk_version, "inconsistent SDK version")
        _pins({k: macro[k] for k in ("dependency_sha256", "source_sha256", "expanded_sha256")})
        if workspace is not None:
            inputs = _pins(macro["inputs"])
            require(inputs and macro_fingerprint(inputs) == macro["source_sha256"]
                    and all(digest(workspace / path) == pin for path, pin in inputs.items()),
                    "macro source inputs changed")
        if capture_dir is not None:
            for filename, pin in (("expanded.rs", "expanded_sha256"), ("typed.mir", "mir_sha256"),
                                  ("dependencies.txt", "dependency_sha256")):
                require(digest(capture_dir / filename) == macro[pin], "macro artifact changed: " + filename)
        require(replay.get("status") == "replayed" and not replay.get("diagnostics"),
                "complete independent codec replay required")
        profile = profiles.profile(rust_sha256=identity, sdk_version=sdk_version,
                                   host_version=macro.get("host_version") or "unverified-model-only",
                                   compiler_version=macro["compiler_version"], features=macro["features"],
                                   target=macro["target"], expansion_sha256=macro["expanded_sha256"],
                                   lean_toolchain=replay["lean_toolchain"])
        files = [project_path(replay_dir, replay[k]) for k in ("source", "replay_source", "log", "replay_log")]
        imports = _pins(replay["dependencies"])
        require(imports and all(digest(project_path(library, k)) == v for k, v in imports.items()),
                "codec model imports changed")
        require(digest(files[0]) == replay["proof"], "different codec proof")
        assumptions, statements = replay["assumptions"], replay["statements"]
        previous = model_pins(registry, files[0].read_bytes(), profile["lean_toolchain"], imports, assumptions)
        require(not previous or previous == statements, "codec theorem pins changed")
        entries = publish(registry, profile, *files, statements, assumptions=assumptions,
                          dependencies={}, imports=imports)
        result.update(status="indexed", entries=entries, rechecked=sorted(previous))
    except (CheckError, ValueError, TypeError, KeyError, OSError) as exc:
        result.update(reason=str(exc), diagnostics=[str(exc)])
    return result
