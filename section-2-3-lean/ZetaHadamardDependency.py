"""Materialize the pinned Lean sources needed for the zeta Hadamard identity."""

import argparse
import io
import re
import tarfile
from pathlib import Path
from urllib.request import urlopen


PACKAGES = {
    "Zeta": ("smmercuri/zeta", "4704234df2d97563936adcaf0b89e2f8955389f9"),
    "PrimeNumberTheoremAnd": (
        "smmercuri/PrimeNumberTheoremAnd", "16a8986210e61636b13d58cec400e8c467441b70"
    ),
    "Architect": ("hanwenzhu/LeanArchitect", "9f3bb53916b9d6fa05b7777389e1844f82b1c9a6"),
}
IMPORT = re.compile(r"^(?:(?:public|meta) )*import ([\w.]+)", re.MULTILINE)


def download_sources(repository, revision, module_prefix):
    url = f"https://codeload.github.com/{repository}/tar.gz/{revision}"
    with urlopen(url, timeout=90) as response:
        data = response.read()
    with tarfile.open(fileobj=io.BytesIO(data), mode="r:gz") as archive:
        sources = {}
        for member in archive:
            relative = member.name.partition("/")[2]
            if not member.isfile():
                continue
            if relative == "LICENSE" or relative == f"{module_prefix}.lean" or (
                relative.startswith(f"{module_prefix}/") and relative.endswith(".lean")
            ):
                sources[relative] = archive.extractfile(member).read()
    return sources


def materialize(destination, source_dirs):
    sources = {}
    for prefix, (repository, revision) in PACKAGES.items():
        source_dir = source_dirs.get(prefix)
        if source_dir is None:
            sources[prefix] = download_sources(repository, revision, prefix)
        else:
            relative_paths = [path.relative_to(source_dir) for path in (source_dir / prefix).rglob("*.lean")]
            relative_paths.extend(Path(name) for name in ("LICENSE", f"{prefix}.lean")
                                  if (source_dir / name).is_file())
            sources[prefix] = {path.as_posix(): (source_dir / path).read_bytes()
                               for path in relative_paths}

    modules = {}
    pending = ["Zeta.ArgZeta.ShiftIdentity"]
    while pending:
        name = pending.pop()
        prefix = name.split(".", 1)[0]
        if name in modules or prefix not in sources:
            continue
        relative = name.replace(".", "/") + ".lean"
        data = sources[prefix][relative].replace(b"\r\n", b"\n")
        modules[name] = (relative, data)
        pending.extend(IMPORT.findall(data.decode("utf-8-sig")))

    destination.mkdir(parents=True, exist_ok=True)
    for relative, data in sorted(modules.values()):
        target = destination / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        if not target.is_file() or target.read_bytes() != data:
            target.write_bytes(data)
    for prefix, package in sources.items():
        if "LICENSE" in package:
            (destination / f"LICENSE-{prefix}").write_bytes(package["LICENSE"])
    print(f"Prepared {len(modules)} Lean modules at {destination}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--destination", type=Path,
                        default=Path(__file__).resolve().parent / ".lake" / "chen-zeta-hadamard")
    parser.add_argument("--zeta", type=Path)
    parser.add_argument("--pnt", type=Path)
    parser.add_argument("--architect", type=Path)
    args = parser.parse_args()
    materialize(args.destination, {"Zeta": args.zeta, "PrimeNumberTheoremAnd": args.pnt,
                                   "Architect": args.architect})
