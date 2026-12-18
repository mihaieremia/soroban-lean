"""Privacy hygiene and anti-special-casing gate for the public repository."""

import ast
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

REPO = Path(__file__).resolve().parents[2]
CORE = REPO / "cli" / "srbl_core"
TESTS = REPO / "cli" / "tests"

# Lowercase SHA-256 digests of forbidden private tokens (zero raw private strings in repo).
FORBIDDEN_TOKEN_SHA256: frozenset[str] = frozenset(
    {
        "08b0c6bc243b9cdc9c0be4b0933e5173a4c9d1a0e625023ebff64df48d32c911",
        "08c21c7c5996ce23f68a734a93ec2c1aabef73b2c15e6f985f03cff7f384ce93",
        "09c906201a067469cdecf6639edefa0ec3676ad77c7977bf29c6de2f8ec14627",
        "0ffb2adb5a6856be61f0d74025d5c9e95e1b32571396391973214fba9e290a98",
        "21333fdb647969e3b1bdda0d469e9d836015856ca7a7c79ab6d381c6761758c6",
        "27cf37543a40dcc6d285c89f19116fded1bcaa09092eab31ebd222f3995423d6",
        "2d96b3f23f683dfdb9b579b8cf1065cc968f8c28d93d8dcf171f09e7647dd31d",
        "3d53d32219c2c66fa22b9bb8cabd533d304dafa6b89417b79abeff623f1645d8",
        "3fdbfbaeae8489c2d89550cf3093773c5c81a5235315162a7dab2d45b51ca941",
        "4080625c394f00726f52d671912cc1911699065a36eda35c06444532e68ef291",
        "474f68672f6dc3eb02105af2e39714b1b889134eb01f1fd3608c3b0393deb27a",
        "540d28e71b28a672a6a1a43975af25a2497c37183cb84f90704b1ce4e4025133",
        "5d83b002c6ecca3517f25db51bfe1df027c182ec1133064fe489513b1dab1a33",
        "5f38b8ff4a0f22845447a3fad52fae01bcd4c0411921f2207a34c1e386615d9b",
        "60094c37d55502e8333c907819e4a2ab6a39da9b98397f1c12bda1c47f3ec029",
        "6111606cee22260ef473885a27a5572f3d234bfa531ebdb933febd5aa2e731dc",
        "634275ae7835a7d6351d84a95dacc50fc0c9bc76cbe9345253429c8212bbf679",
        "643610ec17ea2a79f8e3abf24fae18849eeefd1ddf11451cc1135fc8224c5428",
        "6fc605e21309e78435c521954b9eebdff0c23b7a931c66765b87e8dd04797937",
        "71546855d6279ef70d20909b292c42c2dcb02cd06bde01485da52d13e304ebf4",
        "72140128d7138962f81e507d37a0a88263c85eae9762a7931d3897cfdbc1d03a",
        "75453fe82c027941f75f710f832144611b619c768e356ce53d8e3898c23cb9db",
        "7abe1108fa1d385926fb2f4d65ea51d6eee52787262146cab279018a3aed5dda",
        "7b8773138f90fc33aa03a3975c1e85fec2c4f41c4ebcf864e3c9c5b8632d7d3c",
        "7da909e1b2c078c8fde3b84d96cee2c994c8fa133b813564227c442be7299eb9",
        "8e74df0a2a5c43731a9a49417f1d759470f19d7ea188474788b3197be60e8995",
        "950d63925060817812401534c149e07afb8d348ce2510e63832806a4ce0fb4d0",
        "99d13377b58d3b09579d1ce0d932e43eebcd947cb3d14d6064e998bc39901b4d",
        "9de8a206b4caad8cae13b687517d9efb69c2caf7f6eebf13d7ffbb66891181ac",
        "9ecf3ca59223b7eed2f882592227728370a620273b205b5df6f9b967687f39d4",
        "a67d265385bd379aa2f2460da2c92eedde83bad542f62ddae37a2ce538a127c2",
        "a6e1174c6655b56262a7aa20bd3a8d6d3fb434d3655a16377f6db4c9602b2df6",
        "a89a04616a4e43376578ecbb0f97c9c017a0047e9f0d02e26b3a327c74c3225c",
        "a8d91c33ed5bcdf1b46454eecbb53ae0ec5908f3eb3aeb2767b1ca4a5e538179",
        "b00a960eba2fee233a5926269643465b011d467a12c3ca23f7fff6cdd25068e9",
        "b09c04e36c99f80baecae6bfa6eb0ff7a45a78caeab7ded885807da7b595a003",
        "b5ba9c333f274021728177b7a7739e56d00963f3a14a42253b2125d42b11e4ff",
        "b77b2db1613f17c80b04a9c33390bf88eadef8470512d0e1f3ae585cea551517",
        "d51f791051c2e5f9112c57109acd4d7b9b5788df79db36fa24c09c3c9ee8a569",
        "d5f89d28fa3ca775e0adf97c3135d95b490a398b14bc5952b09e61f0e69b232d",
        "e7336c65e93e1b311e543977787ad4e18e7e4d861eb3a6a544e2689a7e96acf6",
        "ef8504dbf7a475c4510bf58ead5c9d38508c00e642e3f3bac85d79949b1a0df4",
        "f7b2517a2fb51d1888c1c32f5efc08e684094001b4db9aaffdb1cfd5538a88a0",
        "fb9dc226903573dabfe1105d08edeb1e6130b8ff55e56c43d6465a65f431dc45",
    }
)

PROTOCOL_SUFFIXES = ("bridge", "calls", "codec", "helpers", "proofs")
FORBIDDEN_TABLE_NAMES = frozenset({"_REVIEWED", "_CASES", "_FILES", "_BOUNDARY", "_PINS"})
REVIEW_CALL_MODULES = frozenset({"functional_specs.py", "functional_review.py"})

_TOKEN_RE = re.compile(r"[A-Za-z0-9_-]+")
_SUBTOKEN_RE = re.compile(r"[A-Za-z0-9]+")


def extract_normalized_tokens(text: str) -> set[str]:
    """Extract normalized lowercase tokens and sub-tokens from text."""
    tokens: set[str] = set()
    for match in _TOKEN_RE.finditer(text):
        raw = match.group(0).lower()
        tokens.add(raw)
        for sub in _SUBTOKEN_RE.finditer(raw):
            tokens.add(sub.group(0))
    return tokens


def scan_text_for_digests(text: str, forbidden_digests: frozenset[str]) -> list[str]:
    """Return sorted SHA-256 digests matching any normalized token in text."""
    if not forbidden_digests:
        return []
    hits: set[str] = set()
    for token in extract_normalized_tokens(text):
        digest = hashlib.sha256(token.encode("utf-8")).hexdigest()
        if digest in forbidden_digests:
            hits.add(digest)
    return sorted(hits)


def scan_text_for_terms(text: str, terms: list[str]) -> list[str]:
    """Return sorted literal terms matched case-insensitively in text."""
    if not terms:
        return []
    lowered = text.lower()
    hits: list[str] = []
    for term in terms:
        clean = term.strip()
        if not clean or clean.startswith("#"):
            continue
        if clean.lower() in lowered:
            hits.append(clean)
    return sorted(set(hits))


def _skip_hygiene_path(rel_parts: tuple[str, ...]) -> bool:
    if not rel_parts:
        return True
    if any(p in {".srbl", ".lake", "target", "__pycache__", ".pytest_cache"} or p.endswith(".egg-info") for p in rel_parts):
        return True
    if len(rel_parts) >= 2 and rel_parts[0] == "cli" and rel_parts[1] in {"build", "dist"}:
        return True
    return False


def tracked_files(repo: Path = REPO) -> list[Path]:
    """Return all git-tracked and non-ignored untracked files in the repository."""
    out = subprocess.run(
        ["git", "-C", str(repo), "ls-files", "-z", "-c", "-o", "--exclude-standard"],
        capture_output=True,
        check=True,
    ).stdout
    paths: list[Path] = []
    for entry in out.split(b"\x00"):
        if entry:
            rel = entry.decode("utf-8", errors="replace")
            if _skip_hygiene_path(Path(rel).parts):
                continue
            path = repo / rel
            if path.is_file():
                paths.append(path)
    return paths


def hardcoded_tables_in_core(core_dir: Path = CORE) -> list[str]:
    """Find module-level hardcoded protocol table assignments in cli/srbl_core."""
    found: list[str] = []
    for py_file in sorted(core_dir.glob("*.py")):
        tree = ast.parse(py_file.read_text(encoding="utf-8"))
        forbidden = set(FORBIDDEN_TABLE_NAMES)
        if py_file.name in REVIEW_CALL_MODULES or py_file.name.startswith("reviewed_"):
            forbidden.add("_CALLS")
        for node in tree.body:
            targets: list[ast.expr] = []
            if isinstance(node, ast.Assign):
                targets = list(node.targets)
            elif isinstance(node, ast.AnnAssign):
                targets = [node.target]
            for target in targets:
                if isinstance(target, ast.Name) and target.id in forbidden:
                    found.append(f"{py_file.name}:{node.lineno}:{target.id}")
    return found


class PrivacyHygieneTest(unittest.TestCase):
    def test_digest_and_terms_scanners_detect_matches(self):
        sample = "contract demo_alpha_endpoint calls beta-service"
        target_digest = hashlib.sha256(b"demo_alpha_endpoint").hexdigest()
        hits = scan_text_for_digests(sample, frozenset({target_digest}))
        self.assertEqual(hits, [target_digest])
        sub_digest = hashlib.sha256(b"beta").hexdigest()
        self.assertEqual(scan_text_for_digests(sample, frozenset({sub_digest})), [sub_digest])
        self.assertEqual(scan_text_for_terms(sample, ["beta-service", "missing"]), ["beta-service"])

    def test_no_forbidden_private_tokens_in_tracked_files(self):
        extra_terms: list[str] = []
        terms_file = os.environ.get("SRBL_FORBIDDEN_TERMS_FILE", "").strip()
        if terms_file:
            extra_terms = Path(terms_file).read_text(encoding="utf-8").splitlines()

        violations: list[str] = []
        for path in tracked_files():
            rel = path.relative_to(REPO).as_posix()
            if scan_text_for_digests(rel, FORBIDDEN_TOKEN_SHA256) or scan_text_for_terms(rel, extra_terms):
                violations.append(f"{rel}: path matched forbidden private token")
            raw = path.read_bytes()
            if b"\x00" in raw:
                continue
            text = raw.decode("utf-8", errors="ignore")
            digest_hits = scan_text_for_digests(text, FORBIDDEN_TOKEN_SHA256)
            if digest_hits:
                violations.append(f"{rel}: matched forbidden SHA-256 digest(s) {digest_hits}")
            term_hits = scan_text_for_terms(text, extra_terms)
            if term_hits:
                violations.append(f"{rel}: matched {len(term_hits)} forbidden term(s)")
        self.assertFalse(violations, "\n".join(violations))

    def test_srbl_forbidden_terms_file_env_behavior(self):
        with tempfile.TemporaryDirectory() as tmp:
            terms_path = Path(tmp, "terms.txt")
            terms_path.write_text("# comment\nsynthetic_forbidden_probe\n", encoding="utf-8")
            terms = terms_path.read_text(encoding="utf-8").splitlines()
            self.assertEqual(
                scan_text_for_terms("fn synthetic_forbidden_probe() {}", terms),
                ["synthetic_forbidden_probe"],
            )

    def test_no_protocol_specific_modules_or_tests_remain(self):
        bad_core: list[str] = []
        for path in sorted(CORE.glob("*.py")):
            stem = path.stem
            if stem.startswith("blend_"):
                bad_core.append(path.name)
                continue
            for sfx in PROTOCOL_SUFFIXES:
                if stem.endswith(f"_{sfx}"):
                    prefix = stem[: -len(f"_{sfx}")]
                    if scan_text_for_digests(prefix, FORBIDDEN_TOKEN_SHA256):
                        bad_core.append(path.name)
        bad_tests: list[str] = []
        for path in sorted(TESTS.glob("test_*.py")):
            stem = path.stem
            if stem.startswith("test_blend_"):
                bad_tests.append(path.name)
                continue
            for sfx in PROTOCOL_SUFFIXES:
                if stem.endswith(f"_{sfx}"):
                    prefix = stem[len("test_") : -len(f"_{sfx}")]
                    if scan_text_for_digests(prefix, FORBIDDEN_TOKEN_SHA256):
                        bad_tests.append(path.name)
        self.assertEqual(bad_core, [], f"Protocol-specific core modules remain: {bad_core}")
        self.assertEqual(bad_tests, [], f"Protocol-specific test modules remain: {bad_tests}")

    def test_no_hardcoded_protocol_tables_in_core(self):
        tables = hardcoded_tables_in_core()
        self.assertEqual(tables, [], f"Hardcoded protocol tables remain: {tables}")

    def test_srbl_scratch_is_gitignored_and_untracked(self):
        gitignore = (REPO / ".gitignore").read_text(encoding="utf-8").splitlines()
        self.assertTrue(
            any(line.strip() in {".srbl", ".srbl/"} for line in gitignore),
            ".srbl/ must be listed in .gitignore",
        )
        tracked_srbl = subprocess.run(
            ["git", "-C", str(REPO), "ls-files", ".srbl/"],
            capture_output=True,
            text=True,
            check=True,
        ).stdout.strip()
        self.assertEqual(tracked_srbl, "", f"Tracked files under .srbl/: {tracked_srbl}")


if __name__ == "__main__":
    unittest.main()
