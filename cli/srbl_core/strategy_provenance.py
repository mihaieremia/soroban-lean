"""Cross-contract reuse is limited to proof programs. Never import a verdict."""
from pathlib import Path
import re

from .evidence import fingerprint, model_inputs
from .execution import digest, require
from .lean import PROOF_FILE, compare_statements


def validate_directory(args):
    directory = getattr(args, "knowledge", None)
    if directory is not None:
        require(args.auto_repair, "--knowledge requires --auto-repair")
        require(not directory.exists() or directory.is_dir(), "--knowledge must be a directory")
        for root in (args.workspace, getattr(args, "synthetic_root", None)):
            require(not root or not directory.resolve().is_relative_to(root.resolve()),
                    "keep --knowledge outside the workspace and synthetic root")


def dependencies(scan):
    """Match external dependencies across projects with different workspace names."""
    lock = scan["lockfile"]
    path = Path(lock["path"])
    require(digest(path) == lock["after_sha256"], "lockfile changed during strategy search")
    header, *packages = path.read_text().split("[[package]]")
    normalized = []
    for package in packages:
        match = re.search(r'^name = "([^"]+)"$', package, re.M)
        if match and match[1] in scan["members"] and not re.search(r"^source =", package, re.M):
            # Keep version and dependency edges. Do not mask changes to external crates.
            package = package[:match.start(1)] + "$member" + package[match.end(1):]
        normalized.append(package.strip())
    return fingerprint([header, sorted(normalized)])


def compatibility(scan, runtime, row, lean, path):
    """Select plausible tactics independently of the current implementation."""
    abi = row["abi"]
    signature = path.read_text().replace(row["root"], "{root}").replace(row["theorem"], "{claim}")
    domain = dict(inputs=[i["type"] for i in abi["inputs"]], outputs=abi["outputs"],
                  assumptions=row["goal"].get("assumptions", []), adapter=row.get("adapter", {}))
    return dict(schema="srbl-proof-compatibility-v1",
                runtime_sha256=fingerprint([runtime, digest(lean / "lean-toolchain"), dependencies(scan)]),
                imports_sha256=fingerprint(row["imported_models"]), domain_sha256=fingerprint(domain),
                predicate_sha256=fingerprint(signature))


class Knowledge:
    """Optional strategy directory. Calls from automatic.verify_method are per subject."""

    def __init__(self, args):
        self.knowledge = getattr(args, "knowledge", None)
        self.auto_repair = args.auto_repair
        self.runtime = None

    def knowledge_candidates(self, row, lean, statement, supplied, path):
        if not self.knowledge:
            return []
        from .strategies import candidates
        require(self.runtime, "missing proof runtime")
        key = compatibility(self.scan, self.runtime, row, lean, path)
        options = candidates(self.knowledge, key, row["root"], limit=min(self.attempts, 4))
        row["knowledge"] = dict(compatibility_sha256=fingerprint(key), statement_sha256=statement,
                                signature_sha256=digest(path), candidate_key=row["candidate_key"],
                                candidates=[dict(id=r["id"], provenance=r["provenance"]) for r in options])
        return options

    def publish_knowledge(self, row, lean, statement, supplied, path, winning_proposal):
        if not self.knowledge or not winning_proposal:
            return
        from .strategies import publish
        receipt = row["knowledge"]
        key = compatibility(self.scan, self.runtime, row, lean, path)
        require(receipt["compatibility_sha256"] == fingerprint(key)
                and receipt["statement_sha256"] == statement == row["statement_sha256"]
                and receipt["signature_sha256"] == digest(path)
                and receipt["candidate_key"] == row["candidate_key"]
                and row["imported_models"] == model_inputs(lean.parent / "signature-imports.log"),
                "strategy dependencies changed")
        replay = lean.parent / "replay"
        require(row.get("replay") == "passed" and
                row["status"] in ("proved_under_assumptions", "checked_under_adapter")
                and row["proof_sha256"] == digest(lean / PROOF_FILE) == digest(replay / PROOF_FILE),
                "strategy needs current proof and clean replay")
        for project in (lean, replay):
            require(row["model"] == {p.name: digest(p) for p in (project / "EndpointScan").glob("*.lean")},
                    "strategy subject changed during replay")
        name = row["theorem"]
        compare_statements(replay / "proof.log", [name], {name: statement})
        proof = row["proof_repair"]
        last = proof["attempts"][-1]
        require(proof["winning_proposal"] == winning_proposal
                and proof["status"] == last["status"] == "candidate_checked"
                and last["proposal_sha256"] == fingerprint(winning_proposal)
                and last["candidate_sha256"] == row["proof_sha256"],
                "unverified strategy proposal")
        provenance = {k: row[k] for k in ("statement_sha256", "proof_sha256", "candidate_key", "replay")}
        provenance.update(model_sha256=fingerprint(row["model"]), replay_sha256=digest(replay / "proof.log"),
                          lock_sha256=self.scan["lockfile"]["after_sha256"])
        if proof.get("strategy_id"):
            require(proof["strategy_id"] == last["strategy_id"]
                    and any(item["id"] == proof["strategy_id"] for item in receipt["candidates"]),
                    "unidentified strategy origin")
            receipt["rechecked"] = proof["strategy_id"]
        receipt["published"] = publish(self.knowledge, key, winning_proposal, provenance)
