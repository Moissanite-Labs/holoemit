"""Export the Lean proof closure as one standalone ground0 package."""

import argparse
import hashlib
import json
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[2]
SOURCES = ("IR", "RegAlloc", "E8/Arithmetic", "E8/Lattice", "E8/Schedule",
           "E8/Block", "E8/Bounds", "E8/Cell", "E8/Wire")
IMPORT = re.compile(r"^import ([\w.]+)\n", re.M)
DECL = re.compile(r"^(namespace|end|theorem) ([\w.']+)", re.M)

LAKEFILE = """name = "E8Pass"
version = "0.1.0"
defaultTargets = ["E8Pass", "VerifyAxioms"]

[[lean_lib]]
name = "E8Pass"

[[lean_lib]]
name = "VerifyAxioms"
"""

README = """# HoloEmit lattice lowering

E8Pass combines the register allocator, lattice and integer proofs, allocation
certificates, block schedules, wire addressing and spherical codebook. The
standalone package excludes the E8 kernel renderers and test harness. Arithmetic
adapted from ground0 is credited in the source.

VerifyAxioms lists one query per declared theorem in source order. Capture its
live stdout as axioms_manifest.txt for inclusion in ground0. The expected
dependency set is empty for each theorem.
"""


def digest(data):
    return hashlib.sha256(data).hexdigest()


def declarations(source):
    """Read the named namespace blocks and theorem headers used here."""
    scope = []
    for kind, name in DECL.findall(source):
        if kind == "namespace":
            scope.append(name)
        elif kind == "end":
            if not scope or scope.pop() != name:
                raise ValueError(f"Unmatched end {name}")
        else:
            yield ".".join([*scope, name])
    if scope:
        raise ValueError(f"Unclosed namespace {scope}")


def package():
    proof = ["import Init"]
    seen = {"Init"}
    names, sources = [], []
    arithmetic = 0
    for stem in SOURCES:
        path = f"lean/HoloEmit/{stem}.lean"
        module = "HoloEmit." + stem.replace("/", ".")
        raw = (ROOT / path).read_bytes()
        source = raw.decode("utf-8")
        missing = set(IMPORT.findall(source)) - seen
        if missing:
            raise ValueError(f"{path} requires {sorted(missing)}")
        seen.add(module)
        body = IMPORT.sub("", source)
        if stem in ("IR", "RegAlloc"):
            # Omit the original module headers and architecture commentary.
            body = re.sub(r"^/-.*?-/\n", "", body, flags=re.M | re.S)
        proof.append(f"-- {path}\n{body.strip()}")
        local = list(declarations(body))
        names.extend(local)
        if stem == "E8/Arithmetic":
            arithmetic = len(local)
        sources.append({"module": module, "path": path, "sha256": digest(raw),
                        "theorem_count": len(local)})
    if not arithmetic or len(names) <= arithmetic or len(set(names)) != len(names):
        raise ValueError("Missing or duplicate theorem declarations")

    toolchain = (ROOT / "lean/lean-toolchain").read_bytes()
    lake = json.loads((ROOT / "lean/lake-manifest.json").read_bytes())
    if lake["packages"] or toolchain.strip() != b"leanprover/lean4:v4.36.0":
        raise ValueError("Unexpected toolchain or dependencies")
    lake["name"] = "E8Pass"
    queries = "".join(f"#print axioms {name}\n" for name in names)
    files = {
        "E8Pass.lean": ("\n\n".join(proof) + "\n").encode(),
        "VerifyAxioms.lean": ("import E8Pass\n\n" + queries).encode(),
        "lean-toolchain": toolchain,
        "lake-manifest.json": (json.dumps(lake, indent=2, sort_keys=True) + "\n").encode(),
        "lakefile.toml": LAKEFILE.encode(),
        "README.md": README.encode(),
        "LICENSE": (ROOT / "LICENSE").read_bytes(),
    }
    manifest = {
        "slug": "holoemit-e8-pass-lean",
        "toolchain": toolchain.decode().strip(),
        "modules": ["E8Pass"],
        "targets": ["E8Pass", "VerifyAxioms"],
        "sources": sources,
        "files": {name: digest(data) for name, data in files.items()},
        "public_theorems": len(names),
        "reused_arithmetic_theorems": arithmetic,
        "pass_theorems": len(names) - arithmetic,
        "theorems": names,
    }
    return files, manifest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--manifest", action="store_true", help="print source inventory as JSON")
    mode.add_argument("--export", type=Path, help="create a new package directory")
    parser.add_argument("--audit-log", type=Path, help="include live VerifyAxioms stdout in export")
    args = parser.parse_args()
    files, manifest = package()
    if args.audit_log:
        if not args.export:
            parser.error("--audit-log requires --export")
        log = args.audit_log.read_bytes()
        expected = [f"'{name}' does not depend on any axioms" for name in manifest["theorems"]]
        if log != ("\n".join(expected) + "\n").encode():
            parser.error("unexpected VerifyAxioms output")
        files["axioms_manifest.txt"] = log
    if args.manifest:
        print(json.dumps(manifest, indent=2, sort_keys=True))
    else:
        args.export.mkdir()
        for name, data in files.items():
            (args.export / name).write_bytes(data)


if __name__ == "__main__":
    main()
