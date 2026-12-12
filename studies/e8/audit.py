"""Audit the built package. The meta-level proof inspection is outside its imports."""

import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))
import package


def lean(file, **extra):
    env = dict(os.environ, CUDA_VISIBLE_DEVICES="", LEAN_NUM_THREADS="1", **extra)
    return subprocess.check_output(["lake", "env", "lean", file], cwd=ROOT / "lean",
                                   env=env, text=True)


def main():
    files, manifest = package.package()
    recorded = (HERE / "ground0.json").read_text()
    if recorded != json.dumps(manifest, indent=2, sort_keys=True) + "\n":
        raise ValueError("ground0.json is stale")
    # Do not allow a newly added theorem to silently escape the export.
    names = manifest["theorems"]
    closure = {ROOT / entry["path"] for entry in manifest["sources"]}
    base = ROOT / "lean/HoloEmit/E8"
    for path in [base.with_suffix(".lean"), *base.rglob("*.lean")]:
        text = path.read_text()
        count = len(re.findall(r"(?m)^\s*(?:private\s+)?theorem\s+", text))
        if count != len(list(package.declarations(text))) or (count and path not in closure):
            raise ValueError(f"unaccounted theorem in {path.name}")
    with tempfile.TemporaryDirectory() as td:
        query = Path(td) / "Audit.lean"
        query.write_bytes(files["VerifyAxioms.lean"].replace(b"import E8Pass", b"import HoloEmit.E8"))
        log = lean(query)
        expected = "".join(f"'{name}' does not depend on any axioms\n" for name in names)
        if log != expected or log != (HERE / "axioms_manifest.txt").read_text():
            raise RuntimeError(f"axiom audit mismatch\n{log}")
        keys = Path(td) / "names"
        keys.write_text("\n".join(names) + "\n")
        binders = lean(HERE / "CheckBinders.lean", E8_THEOREMS=str(keys)).strip()
        if not re.fullmatch(rf"{len(names)} theorems, \d+ Prop binders, 0 unused", binders):
            raise RuntimeError(binders)
    print(f"{binders}, all axiom lists empty")


if __name__ == "__main__":
    main()
