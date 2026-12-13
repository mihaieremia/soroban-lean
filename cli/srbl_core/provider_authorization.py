"""Explicit, content-pinned scope for production repository property proposals."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

from .demo import offline
from .evidence import fingerprint
from .execution import CheckError, digest, require
from .goals import unique_object
from .infer import _tokens, _Unsupported
from .project import cargo_metadata, contract_targets

FORMAT = "srbl-provider-authorization-v1"
STAGES = ("discover", "propose", "review")


def _regular(path):
    require(path.is_file() and path.absolute() == path.resolve(strict=True),
            "authorization needs regular files without symlinks or parent traversal")
    return path.absolute()


def _sources(root, packages):
    """Only selected Cargo libraries and their src/ trees. No follow-through links."""
    pins = {}
    for package, selection in packages.items():
        manifest = root / selection["manifest"]
        entry = root / selection["entry"]
        src = manifest.parent / "src"
        require(not src.is_symlink(), "linked source directory outside scope")
        paths = {entry}
        for path in src.rglob("*"):
            require(not path.is_symlink(), "linked files or directories outside scope")
            if path.suffix == ".rs":
                paths.add(path)
        require(entry.suffix == ".rs", "expected Rust library source")
        pins[package] = {str(_regular(p).relative_to(root)): digest(p) for p in sorted(paths)}
    return pins


def _snapshot(root, packages, docs):
    files = {"Cargo.lock", "Cargo.toml"} | {v["manifest"] for v in packages.values()}
    return dict(format=FORMAT, workspace=str(root), provider="claude", billing="subscription",
                stages=list(STAGES), packages=packages, sources=_sources(root, packages),
                cargo={f: digest(_regular(root / f)) for f in sorted(files)},
                documents={key: dict(path=str(_regular(p)), sha256=digest(p)) for key, p in docs.items()})


def manifest(workspace, repo_packages=(), *, spec=None, design=None):
    """Generate an exact scope locally. Only an explicit CLI argument opts in."""
    root = Path(workspace).resolve(strict=True)
    metadata = cargo_metadata(root, _regular(root / "Cargo.toml"))
    require(Path(metadata["workspace_root"]) == root, "select the Cargo workspace root")
    packages = {}
    requested = set(repo_packages)
    for pkg, target in contract_targets(metadata):
        name = pkg["name"]
        if requested and name not in requested:
            continue
        require(name not in packages, "ambiguous contract package")
        packages[name] = dict(manifest=str(_regular(Path(pkg["manifest_path"])).relative_to(root)),
                              entry=str(_regular(Path(target["src_path"])).relative_to(root)))
    require(packages and (not requested or requested == set(packages)), "unknown or empty contract selection")
    docs = {key: Path(p) for key, p in dict(spec=spec, design=design).items() if p}
    return _snapshot(root, packages, docs)


def _document(documents, packet):
    title, citation = packet["description"], packet["citation"]
    if citation.startswith("design#"):
        text = Path(documents["design"]["path"]).read_text()
        match = re.fullmatch(r"design#L([1-9][0-9]*) sha256=([0-9a-f]{64})", citation)
        if not match or sha256(text.encode()).hexdigest() != match[2]:
            return False
        text = text.removeprefix("\ufeff")
        return (int(match[1]) == 1 and text.strip() == title or
                text.splitlines()[int(match[1])-1].strip() == title)
    match = re.fullmatch(r"spec#/properties/([0-9]+) sha256=([0-9a-f]{64})", citation)
    if not match:
        return False
    spec = json.loads(Path(documents["spec"]["path"]).read_text(), object_pairs_hook=unique_object)
    if spec.get("format") == "srbl-hybrid-spec-v1":
        spec = spec["source"]
    prop = spec["properties"][int(match[1])]
    return fingerprint(spec) == match[2] and prop["id"] == packet["id"] and prop["description"] == title


def _snippet(root, pins, snippet):
    match = re.fullmatch(r"rust#[A-Za-z0-9_:.\-]+ sha256=([0-9a-f]{64})", snippet["citation"])
    if not match or not isinstance(snippet["rust"], str) or not snippet["rust"].strip():
        return False
    for name, pin in pins.items():
        if pin == match[1]:
            data = _regular(root / name).read_bytes()
            if sha256(data).hexdigest() != pin:
                return False
            # Delimit tokens to reject a partial identifier, comment or literal.
            return " " + snippet["rust"] + " " in " " + " ".join(_tokens(data.decode())) + " "
    return False


class Authorization:
    """A trusted CLI constructs packets. Check their citations on every dispatch."""

    def __init__(self, path, scope):
        self.path = _regular(path)
        self.root = Path(scope["workspace"])
        self.scope = scope
        raw = path.read_bytes()
        self.sha256 = sha256(raw).hexdigest()
        require(json.loads(raw, object_pairs_hook=unique_object) == scope,
                "authorization does not match the repository, selected packages, source or documents")

    def check(self, stage, packet):
        try:
            self._check(stage, packet)
        except (OSError, ValueError, TypeError, KeyError, AttributeError, IndexError, _Unsupported) as exc:
            raise CheckError("invalid production authorization or packet") from exc

    def _check(self, stage, packet):
        require(stage in STAGES, "stage outside production property scope")
        require(digest(_regular(self.path)) == self.sha256, "authorization changed")
        docs = {k: Path(v["path"]) for k, v in self.scope["documents"].items()}
        require(_snapshot(self.root, self.scope["packages"], docs) == self.scope,
                "authorized inputs changed")
        package, name = packet["target"].split("::")
        require(package in self.scope["packages"] and name == packet["abi"]["name"],
                "target outside authorized package or ABI")
        allowed = {"target", "abi", "instruction", "citation"}
        allowed.add("claim" if stage == "review" else "rejection")
        if "rust" in packet:
            allowed.update(("rust", "helpers", "incomplete", "context_sha256"))
            require(stage in ("discover", "review") and packet.keys() <= allowed
                    and packet["citation"].startswith("rust#" + packet["target"] + " sha256=")
                    and _snippet(self.root, self.scope["sources"][package], packet),
                    "source outside authorized package")
            for helper in packet["helpers"]:
                require(helper.keys() == {"rust", "citation"} and
                        any(_snippet(self.root, pins, helper) for pins in self.scope["sources"].values()),
                        "helper outside authorized source files")
        else:
            allowed.update(("description", "id"))
            require(stage in ("propose", "review") and packet.keys() <= allowed
                    and _document(self.scope["documents"], packet),
                    "requirement outside authorized documents")


def load(args, out):
    path = getattr(args, "authorization", None)
    if path is None:
        return None
    require(getattr(args, "repository", False) and args.provider == "claude"
            and args.mode in ("hybrid", "assisted") and args.synthetic_root is None,
            "--authorization requires an explicit Claude repo run without --synthetic-root")
    require(not path.resolve().is_relative_to(args.workspace.resolve())
            and not path.resolve().is_relative_to(out.resolve()),
            "keep --authorization outside the repository and evidence directory")
    return Authorization(path, manifest(args.workspace, getattr(args, "repo_packages", ()),
                                        design=args.design, spec=args.spec))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workspace", type=Path, required=True)
    parser.add_argument("--package", dest="repo_packages", action="append", default=[])
    parser.add_argument("--design", type=Path)
    parser.add_argument("--spec", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    offline()
    try:
        require(not args.out.resolve().is_relative_to(args.workspace.resolve()),
                "keep --out outside the workspace")
        scope = manifest(args.workspace, args.repo_packages, spec=args.spec, design=args.design)
        with args.out.open("x") as stream:
            json.dump(scope, stream, sort_keys=True, indent=2)
            stream.write("\n")
    except (OSError, CheckError, ValueError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
