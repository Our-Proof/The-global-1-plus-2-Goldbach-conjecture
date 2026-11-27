"""Verify the pinned Apache-2.0 Mertens and Dirichlet zero-count sources."""
import argparse
from pathlib import Path
from urllib.request import urlopen


REVISION = "330a61c74684d9da2950697ff068a9965592f3ac"
BASE = "https://raw.githubusercontent.com/calr3/ternary-goldbach/" + REVISION + "/"
PRELIM = "TernaryGoldbach/Prelim/"
ROOT = Path(__file__).resolve().parent / "ChenSections"


def source(path, local):
    if local:
        return (local / path).read_text(encoding="utf-8-sig")
    with urlopen(BASE + path, timeout=45) as response:
        return response.read().decode("utf-8").replace("\r\n", "\n")


def scope_mertens_helpers(upstream):
    """Keep the imported PNT+ helper declarations inside the Mertens namespace."""
    start = "section EulerMaclaurin\n"
    end = "\nend Real\n\nsection Issue1584"
    if upstream.count(start) != 1 or upstream.count(end) != 1:
        raise ValueError("Unexpected Euler–Maclaurin helper section in the pinned source")
    return (upstream.replace(start, "namespace TernaryGoldbach.PNTMertens\n\n" + start, 1)
            .replace("theorem Filter.EventuallyEq.iff_eventually ",
                     "theorem eventuallyEq_iff_eventually ", 1)
            .replace("namespace Real\n\nopen Filter Asymptotics",
                     "section\n\nopen Real Filter Asymptotics", 1)
            .replace(end, "\nend\n\nend TernaryGoldbach.PNTMertens\n\nsection Issue1584", 1))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-dir", type=Path, help="local checkout of the pinned commit")
    args = parser.parse_args()
    directory = ROOT / "UpperErrorTernary"
    expected = {
        ROOT / "UpperErrorPNT.lean": scope_mertens_helpers(source(PRELIM + "PNTMertens.lean", args.source_dir)),
        directory / "LICENSE": source("LICENSE", args.source_dir),
        directory / "NOTICE": source("NOTICE", args.source_dir),
    }
    for name, old_import, new_import in (
        ("LGrowth", "TernaryGoldbach.Prelim.GaussInduced", "ChenSections.UpperErrorTernary.Residues"),
        ("ZeroCount", "TernaryGoldbach.Explicit.LGrowth", "ChenSections.UpperErrorTernary.LGrowth"),
    ):
        upstream = source(f"TernaryGoldbach/Explicit/{name}.lean", args.source_dir)
        expected[directory / f"{name}.lean"] = upstream.replace(
            "import " + old_import, "import " + new_import, 1
        )
    origin = source(PRELIM + "GaussInduced.lean", args.source_dir)
    residue = origin[origin.index("/-- Sums over `ZMod N`") :].split("\n\n")[0].strip()
    actual = (directory / "Residues.lean").read_text(encoding="utf-8-sig")
    if residue != actual.split("namespace TernaryGoldbach\n", 1)[1].split("\nend TernaryGoldbach")[0].strip():
        raise ValueError("Residues differs from the pinned declaration")
    origin = source("TernaryGoldbach/Explicit/ZetaZeroSums.lean", args.source_dir)
    log_sum = origin[origin.index("theorem sum_inv_sq_le_two") : origin.index("/-- **Line zeros**, sharper")].strip()
    actual = (directory / "LogSum.lean").read_text(encoding="utf-8-sig")
    if log_sum != actual.split("namespace ChenSections.UpperErrorTernary\n", 1)[1].split("\nend ChenSections.UpperErrorTernary")[0].strip():
        raise ValueError("LogSum differs from the pinned declarations")
    origin = source(PRELIM + "MertensProduct.lean", args.source_dir)
    declarations = origin[origin.index("/-- `∑_{a < n ≤ b}") : origin.index("theorem exp_gamma_lt")]
    declarations = declarations[:declarations.rindex("/--")].strip()
    origin = source(PRELIM + "SmallMertens.lean", args.source_dir)
    identity = origin[origin.index("/-- `∑_{m ≤ n} Λ(m) f(m)") : origin.index("def Utab")]
    identity = identity[:identity.rindex("/--")].strip()
    actual = (directory / "PrimePowers.lean").read_text(encoding="utf-8-sig")
    start = actual.index(declarations.splitlines()[0])
    end = actual.index("end ChenSections.UpperErrorTernary")
    middle = actual.index(identity.splitlines()[0], start)
    if actual[start:middle].strip() != declarations or actual[middle:end].strip() != identity:
        raise ValueError("PrimePowers declarations differ from the pinned sources")
    for output, content in expected.items():
        if output.read_text(encoding="utf-8-sig").strip() != content.strip():
            raise ValueError(f"{output.name} differs from the pinned source")
    print(f"Verified Mertens and zero-count modules, eight extracted declarations and licenses at {REVISION}")


if __name__ == "__main__":
    main()
