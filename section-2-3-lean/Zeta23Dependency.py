"""Prepare the pinned Weil formula library for the project's Lean version."""

import argparse
import hashlib
import io
import subprocess
import sys
import tarfile
from pathlib import Path
from urllib.request import urlopen


REVISION = "cec57f919ccf34e5fa5372b4ba332f7c848bbb6e"
REPOSITORY = "PalomarArchive/anthropics--zeta-23-lean--94784dd69547"
PATCH = Path(__file__).with_name("Zeta23Port.py").resolve()


def read_upstream(source):
    if source is not None:
        paths = [*(source / "Zeta23").rglob("*.lean"), source / "LICENSE", source / "NOTICE"]
        return {path.relative_to(source).as_posix(): path.read_bytes() for path in paths}

    with urlopen(f"https://codeload.github.com/{REPOSITORY}/tar.gz/{REVISION}", timeout=90) as response:
        archive_bytes = response.read()
    with tarfile.open(fileobj=io.BytesIO(archive_bytes), mode="r:gz") as archive:
        result = {}
        for member in archive:
            relative = member.name.partition("/")[2]
            if member.isfile() and (relative in {"LICENSE", "NOTICE"} or
                                    (relative.startswith("Zeta23/") and relative.endswith(".lean"))):
                result[relative] = archive.extractfile(member).read()
    return result


def prepare(destination, source):
    stamp = f"{REVISION}\n{hashlib.sha256(PATCH.read_bytes()).hexdigest()}\n"
    marker = destination / ".source-revision"
    if marker.is_file() and marker.read_text(encoding="utf-8") == stamp:
        return
    sources = read_upstream(source)
    if "Zeta23/ThmE/MainChi.lean" not in sources:
        raise ValueError("Pinned source lacks the primitive Dirichlet explicit formula")
    for relative, data in sources.items():
        target = destination / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data.replace(b"\r\n", b"\n"))
    subprocess.run([sys.executable, str(PATCH)], cwd=destination, check=True)
    marker.write_text(stamp, encoding="utf-8")
    print(f"Prepared Zeta23 at {destination} from {REVISION}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path)
    parser.add_argument("--destination", type=Path,
                        default=Path(__file__).resolve().parent / ".lake" / "chen-zeta23")
    args = parser.parse_args()
    prepare(args.destination, args.source)
