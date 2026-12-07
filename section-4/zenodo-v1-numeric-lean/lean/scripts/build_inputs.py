#!/usr/bin/env python3
"""Bind a verification run to exact project source/configuration contents."""
from pathlib import Path
import argparse
import hashlib
import json


def snapshot(root):
    paths = [*root.glob("*.lean"), *(root / "Section4").glob("*.lean")]
    paths += [root / name for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain")]
    paths += [root / "scripts" / name for name in (
        "verify_project.sh", "check_sources.py", "audit_axioms.py", "build_inputs.py")]
    return {str(path.relative_to(root)): hashlib.sha256(path.read_bytes()).hexdigest()
            for path in sorted(paths)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent.parent
    output = root / "verification/build-inputs.json"
    current = snapshot(root)
    if args.verify:
        if json.loads(output.read_text()) != current:
            raise SystemExit("FAIL: project verification inputs changed during/after the build")
        print(f"PASS: {len(current)} verification input hashes unchanged")
    else:
        output.parent.mkdir(exist_ok=True)
        output.write_text(json.dumps(current, indent=2, sort_keys=True) + "\n")
        print(f"RECORDED: {len(current)} verification input hashes")


if __name__ == "__main__":
    main()
