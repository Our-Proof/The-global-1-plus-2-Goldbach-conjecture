"""Reconstruct or check the Apache-licensed inputs to the character large sieve.

Run with --verify to compare the checked-in Lean sources with the pinned upstream
revision. For offline verification, also pass --source-dir /path/to/openai/math.
With no --verify, write the same fixed files into ChenSections/UpperErrorOAI.
"""
import argparse
from pathlib import Path
import re
import subprocess
from urllib.request import urlopen

REVISION = "3344da59991ed94f9ba711217b29c1d760badfa6"
RAW = f"https://raw.githubusercontent.com/openai/math/{REVISION}/"
TARGET = Path(__file__).resolve().parent / "ChenSections" / "UpperErrorOAI"
IMPORT = re.compile(r"^(\s*(?:public )?import )(OAI\.[\w.]+)", re.MULTILINE)
ROOTS = (
    "OAI.NumberTheory.Ostmann.Preliminaries.AdditiveSieveProof",
    "OAI.NumberTheory.Ostmann.Characters.PrimitiveCharacterEnergy",
)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-dir", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    visited = set()

    def source(path):
        if args.source_dir:
            repo = args.source_dir.resolve()
            return subprocess.check_output(
                ["git", "-c", f"safe.directory={repo.as_posix()}", "-C", str(repo),
                 "show", f"{REVISION}:{path}"]
            ).decode("utf-8")
        with urlopen(RAW + path, timeout=45) as response:
            return response.read().decode("utf-8")

    def emit(path, data):
        if args.verify:
            if not path.exists() or path.read_text(encoding="utf-8") != data:
                raise SystemExit(f"Source verification failed for {path}")
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data.encode("utf-8"))

    def visit(module):
        if module in visited:
            return
        visited.add(module)
        relative = module[4:].replace(".", "/") + ".lean"
        data = source("lean/OAI/" + relative).replace("\r\n", "\n")
        if module.endswith(".PrimitiveCharacterSieve"):
            # The selected downstream theorem needs only the two unit-sum lemmas.
            data = data[:data.index(" theorem primitive_character_sieve")]
            data = re.sub(r"^import OAI\..*\.(?:FiniteMatrixDuality|ReducedFrequencyEnergy)\n",
                          "", data, flags=re.MULTILINE) + "\nend Ostmann\nend OAI\n"
        for match in IMPORT.finditer(data):
            visit(match[2])
        data = IMPORT.sub(lambda m: m[1] + "ChenSections.UpperErrorOAI." + m[2][4:], data)
        emit(TARGET / relative, data)

    for root in ROOTS:
        visit(root)
    emit(TARGET / "LICENSE", source("LICENSE").replace("\r\n", "\n"))
    print(f"{'Verified' if args.verify else 'Wrote'} {len(visited)} Lean modules at {REVISION}.")


if __name__ == "__main__":
    main()
