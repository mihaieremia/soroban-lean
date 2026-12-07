#!/usr/bin/env python3
"""Self-contained fixture test for `check_standins.py` (pass and drift-detection modes)."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

import check_standins


SCRIPT = Path(__file__).resolve().parent / "check_standins.py"


def run_checker(root: Path, config: Path) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sys.executable, str(SCRIPT), "--root", str(root), "--config", str(config)],
        capture_output=True,
        text=True,
        check=False,
    )


def write_fixture(root: Path, standin_src: str, prod_src: str, extra_prod_src: str, cfg: dict) -> Path:
    (root / "shim.rs").write_text(standin_src)
    (root / "prod_a.rs").write_text(prod_src)
    (root / "prod_b.rs").write_text(extra_prod_src)
    config_path = root / "standins.json"
    config_path.write_text(json.dumps(cfg, indent=2))
    return config_path


def test_passing_fixture() -> None:
    standin_src = """
#[derive(Clone, Debug)]
pub struct Pair {
    // comment ignored by strip()
    pub a: u64,
    pub b: i128,
}

pub enum Mode {
    Fast,
    Safe,
}

pub struct Env;

impl Env {
    #[inline]
    pub fn ledger_seq(&self) -> u32 {
        0
    }
}

pub fn add_one(x: u32) -> u32 {
    x + 1
}

pub struct PartialStruct {
    x: u32,
}

pub enum PartialEnum {
    Alpha,
}
"""
    prod_a = """
/* block comment ignored */
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Pair {
    pub a: u64,
    pub b: i128,
}

pub enum Mode {
    Fast,
    Safe,
}

pub struct PartialStruct {
    pub x: u32,
    pub y: u64,
}

pub enum PartialEnum {
    Alpha,
    Beta(u32),
}

pub fn critical_helper(x: u32) -> u32 {
    x * 2
}
"""
    prod_b = """
pub struct Env;

impl Env {
    pub fn ledger_seq(&self) -> u32 { 0 }
}

pub fn add_one(x: u32) -> u32 { x + 1 }
"""
    pinned_item = check_standins.find(check_standins.strip(prod_a), "fn critical_helper")
    assert pinned_item is not None
    pinned_hash = hashlib.sha256(check_standins.squash(pinned_item).encode()).hexdigest()[:16]

    cfg = {
        "verbatim": [
            {
                "standin": "shim.rs",
                "production": ["prod_a.rs", "prod_b.rs"],
                "items": [
                    "struct Pair",
                    "enum Mode",
                    "impl Env :: fn ledger_seq",
                    "fn add_one",
                ],
            }
        ],
        "subset": [
            {
                "standin": "shim.rs",
                "production": ["prod_a.rs"],
                "items": [
                    "struct PartialStruct",
                    "enum PartialEnum",
                ],
            }
        ],
        "pinned": [
            {
                "production": "prod_a.rs",
                "item": "fn critical_helper",
                "sha256": pinned_hash,
            }
        ],
    }

    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        cfg_path = write_fixture(root, standin_src, prod_a, prod_b, cfg)
        res = run_checker(root, cfg_path)
        assert res.returncode == 0, f"expected pass, got rc={res.returncode}\nstdout={res.stdout}\nstderr={res.stderr}"
        assert "7 items checked, 0 mismatches" in res.stdout, res.stdout


def test_drift_failures() -> None:
    base_standin = """
pub struct Pair {
    pub a: u64,
}

pub struct PartialStruct {
    pub x: u32,
    pub extra: bool,
}
"""
    base_prod = """
pub struct Pair {
    pub a: u64,
    pub b: u64,
}

pub struct PartialStruct {
    pub x: u32,
}

pub fn critical_helper(x: u32) -> u32 {
    x * 3
}
"""
    cfg = {
        "verbatim": [
            {
                "standin": "shim.rs",
                "production": ["prod_a.rs"],
                "items": ["struct Pair", "struct MissingInBoth"],
            }
        ],
        "subset": [
            {
                "standin": "shim.rs",
                "production": ["prod_a.rs"],
                "items": ["struct PartialStruct"],
            }
        ],
        "pinned": [
            {
                "production": "prod_a.rs",
                "item": "fn critical_helper",
                "sha256": "0000000000000000",
            }
        ],
    }

    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        cfg_path = write_fixture(root, base_standin, base_prod, "", cfg)
        res = run_checker(root, cfg_path)
        assert res.returncode == 1, f"expected drift failure, got rc={res.returncode}"
        assert "differs from production" in res.stderr, res.stderr
        assert "not found" in res.stderr, res.stderr
        assert "has members production (prod_a.rs) lacks" in res.stderr, res.stderr
        assert "changed (hash " in res.stderr, res.stderr
        assert "4 items checked, 4 mismatches" in res.stdout, res.stdout


def test_edge_cases() -> None:
    standin_src = """
pub struct Client<'a> {
    _env: &'a u8,
}

impl<'a> Client<'a> {
    pub fn transfer(&self) -> char {
        '"'
    }
}

pub fn escaped_quote() -> char {
    '\\''
}
"""
    prod_src = """
pub struct Client<'a> {
    _env: &'a u8,
}

impl<'a> Client<'a> {
    pub fn transfer(&self) -> char {
        '"'
    }
}

pub fn escaped_quote() -> char {
    '\\''
}

/* unclosed trailing block comment must not infinite-loop
"""
    cfg = {
        "verbatim": [
            {
                "standin": "shim.rs",
                "production": ["prod.rs"],
                "items": [
                    "impl Client<'a> :: fn transfer",
                    "fn escaped_quote",
                ],
            }
        ]
    }
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / "shim.rs").write_text(standin_src)
        (root / "prod.rs").write_text(prod_src)
        cfg_path = root / "standins.json"
        cfg_path.write_text(json.dumps(cfg))
        res = run_checker(root, cfg_path)
        assert res.returncode == 0, (
            f"expected edge-case pass, got rc={res.returncode}\n"
            f"stdout={res.stdout}\nstderr={res.stderr}"
        )
        assert "2 items checked, 0 mismatches" in res.stdout, res.stdout


def main() -> int:
    test_passing_fixture()
    test_drift_failures()
    test_edge_cases()
    print("test_check_standins: all fixture tests passed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
