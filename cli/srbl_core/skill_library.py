"""Security skills every provider loads in front of a stage instruction.

Skills are plain Markdown files with front matter under ``srbl_core/skills``,
shipped as package data so an installed wheel resolves them offline. ``core``
is always loaded. A class skill is loaded when its ``stages`` include the
request's stage and one of its ``triggers`` occurs in the outgoing packet
(the stage instruction and any rejection feedback excluded), or when it is
forced by name. Selection is deterministic: same library, stage and packet
give the same skills, prompt and digest. Receipts record each skill's name,
version and SHA-256 plus the digest of the whole library.

Skills change what a provider looks for. They never change the response
format, the acceptance procedure or any locked requirement.
"""
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
import re

from .execution import CheckError, require

FORMAT = "srbl-skills-v1"
ROOT = Path(__file__).with_name("skills")
STAGES = ("intent", "discover", "review", "propose", "proof", "build_repair", "replay_setup")
MODES = ("auto", "off", "all")
_KEYS = ("name", "version", "description", "stages", "classes", "triggers", "links")
_NAME = re.compile(r"[a-z][a-z0-9-]{0,47}")
_MAX_BODY = 3600
_MAX_LINES = 48
LIMIT = 7  # class skills per request, after core
SATURATION = 3  # trigger hits beyond this add no rank: long lists must not crowd out specific skills
_HEADER = ("SECURITY SKILLS ({format}, library {digest}). Apply them while answering. They change what you "
           "look for, never the required JSON response format or any locked requirement.\n\n")


def _value(raw, key, path):
    raw = raw.strip()
    if key in ("name", "description"):
        return raw
    if key == "version":
        require(raw.isdigit(), f"{path}: version must be an integer")
        return int(raw)
    require(raw.startswith("[") and raw.endswith("]"), f"{path}: {key} must be a [list]")
    inner = raw[1:-1].strip()
    if not inner:
        return []
    items = []
    for part in re.findall(r'"(?:[^"\\]|\\.)*"|[^,]+', inner):
        part = part.strip()
        if part.startswith('"'):
            part = json.loads(part)
        require(part, f"{path}: empty item in {key}")
        items.append(part)
    return items


def parse(text, path="skill"):
    """Return one skill record. Rejects unknown keys, stages and oversize bodies."""
    require(text.startswith("---\n"), f"{path}: missing front matter")
    head, sep, body = text[4:].partition("\n---\n")
    require(sep, f"{path}: unterminated front matter")
    meta = {}
    for line in head.splitlines():
        if not line.strip():
            continue
        key, colon, raw = line.partition(":")
        key = key.strip()
        require(colon and key in _KEYS and key not in meta, f"{path}: unknown or repeated key {key!r}")
        meta[key] = _value(raw, key, path)
    require(set(meta) == set(_KEYS), f"{path}: front matter needs {', '.join(_KEYS)}")
    require(_NAME.fullmatch(meta["name"]), f"{path}: invalid name")
    require(meta["stages"] and set(meta["stages"]) <= set(STAGES), f"{path}: unknown stage")
    require(all(t == t.lower() for t in meta["triggers"]), f"{path}: triggers must be lowercase")
    body = body.strip() + "\n"
    require(len(body) <= _MAX_BODY and body.count("\n") <= _MAX_LINES, f"{path}: body exceeds the size limit")
    digest = sha256(text.encode()).hexdigest()
    return dict(meta, body=body, sha256=digest)


@lru_cache(maxsize=4)
def _load(root):
    skills = {}
    for path in sorted(Path(root).glob("*.md")):
        skill = parse(path.read_text(encoding="utf-8"), path.name)
        require(skill["name"] == path.stem, f"{path.name}: name must equal the file stem")
        skills[skill["name"]] = skill
    require("core" in skills and not skills["core"]["triggers"], "skill library needs a trigger-free core")
    return skills


def load(root=ROOT):
    return _load(str(Path(root).resolve()))


def library_digest(skills=None):
    skills = load() if skills is None else skills
    rows = sorted((s["name"], s["version"], s["sha256"]) for s in skills.values())
    return sha256(json.dumps(rows).encode()).hexdigest()


_DIGEST = re.compile(r"[0-9a-f]{64}")


def _evidence(packet):
    """The packet text a trigger may match: everything except our own instructions.

    Digests are removed so selection never depends on a content hash. Source
    reaches providers as space-separated tokens (`store . get ( & k )`), so a
    trigger matches either the text or the text with all whitespace removed.
    """
    if isinstance(packet, dict):
        packet = {k: v for k, v in packet.items() if k not in ("instruction", "rejection")}
    text = _DIGEST.sub("", json.dumps(packet, sort_keys=True).lower())
    return text, re.sub(r"\s+", "", text)


def select(stage, packet, mode="auto", *, force=(), skills=None, limit=LIMIT):
    """Core first, then class skills ranked by distinct trigger hits (saturating), then name."""
    require(mode in MODES, "unknown skills mode")
    if mode == "off":
        return []
    skills = load() if skills is None else skills
    unknown = set(force) - set(skills)
    require(not unknown, f"unknown skills: {', '.join(sorted(unknown))}")
    text, compact = _evidence(packet)
    ranked = []
    for name, skill in skills.items():
        if name == "core" or stage not in skill["stages"]:
            continue
        # A class skill without triggers is loaded for every request of its stages.
        hits = (min(SATURATION, sum(1 for t in skill["triggers"] if t in text or t in compact))
                if skill["triggers"] else SATURATION)
        if mode == "all" or name in force or hits:
            # Ties go to the more specific skill: the one with fewer triggers.
            ranked.append((name not in force, -hits, len(skill["triggers"]), name))
    ranked.sort()
    chosen = [skills[row[-1]] for row in ranked[:limit if mode == "auto" else None]]
    return ([skills["core"]] if stage in skills["core"]["stages"] else []) + chosen


def manifest(selected, skills=None):
    """The receipt entry: what was loaded and which library it came from."""
    if not selected:
        return dict(format=FORMAT, mode="off", loaded=[], sha256=None)
    return dict(format=FORMAT, library_sha256=library_digest(skills),
                loaded=[dict(name=s["name"], version=s["version"], sha256=s["sha256"]) for s in selected],
                sha256=sha256(render(selected, skills).encode()).hexdigest())


def render(selected, skills=None):
    if not selected:
        return ""
    head = _HEADER.format(format=FORMAT, digest=library_digest(skills)[:16])
    return head + "\n".join(f"## skill: {s['name']} v{s['version']}\n{s['body']}" for s in selected) + "\n"


def compose(stage, prompt, mode="auto", *, force=()):
    """For free-form prompts: prepend selected skills. Returns (prompt, manifest)."""
    require(stage in STAGES, "unknown skill stage")
    selected = select(stage, {"prompt": prompt}, mode, force=force)
    return render(selected) + prompt, manifest(selected)


def describe(skills=None):
    skills = load() if skills is None else skills
    return dict(format=FORMAT, sha256=library_digest(skills),
                skills=[{k: s[k] for k in ("name", "version", "description", "stages", "classes", "links", "sha256")}
                        for s in skills.values()])


def show(name):
    skills = load()
    if name not in skills:
        raise CheckError(f"unknown skill: {name}")
    return skills[name]
