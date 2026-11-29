"""Generate the Lean table from the pinned Section 4 records, using exact units."""
import argparse
from fractions import Fraction
from pathlib import Path
import re
import shlex
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from verify import HEADER, OPTION, check_output


def integer_units(value, scale):
    scaled = Fraction(value) * scale
    if scaled.denominator != 1 or scaled < 0:
        raise ValueError(f"Cannot represent {value} in units of 1/{scale}")
    return scaled.numerator


def balanced(items):
    if len(items) == 1:
        return items[0]
    middle = len(items) // 2
    return f"(.join {balanced(items[:middle])}\n  {balanced(items[middle:])})"


def generate():
    commands = (HERE.parent / "commands.txt").read_text().splitlines()
    blocks = []
    out = ["import CellCertificate", "", "namespace SectionFour", ""]
    count = 0
    for idx, command in enumerate(commands, 1):
        args = shlex.split(command)
        log = (HERE.parent / "runs" / f"{idx:03}.log").read_text().splitlines()
        if log[0] != "> " + command or log[-1] != "exit 0":
            raise ValueError(f"run {idx} header or status")
        lines = [line for line in log[1:-1] if line]
        cells = check_output(lines, args)
        rows = []
        grouped = []
        cell_parameters = []
        for line_no, line in enumerate(log[1:-1], start=2):
            if h := HEADER.fullmatch(line):
                budget = Fraction(h[3])
                grouped.append([])
                labels = re.search(r" logz=([0-9.]+) logy=([0-9.]+) .*? Vlo=([0-9.]+) ", line)
                if labels is None:
                    raise ValueError(f"Missing cutoffs in run {idx}, line {line_no}")
                cell_parameters.append(tuple(map(Fraction, labels.groups())))
            elif m := OPTION.fullmatch(line):
                p, ch, ep, net = map(Fraction, m.groups())
                grouped[-1].append((budget - p - ch - ep, budget, p, ch, ep, net, line_no))
        for (left, right, _, _), options, (log_z, log_y, volume) in zip(cells, grouped, cell_parameters, strict=True):
            _, *terms, option_line = max(options, key=lambda option: option[:-1])
            # Reconstruct the cutoffs from the command, not the display precision.
            step = (Fraction(args[args.index("--grid-step") + 1]) if "--grid-step" in args
                    else Fraction(1, 16) if left < 60 else Fraction(1, 8))
            cutoffs = tuple(step * (left * Fraction(args[args.index(flag) + 1]) // step)
                            for flag in ("--z", "--y"))
            if cutoffs != (log_z, log_y):
                raise ValueError(f"Cutoff mismatch in run {idx}, interval [{left}, {right}]")
            values = [integer_units(left, 256), integer_units(right, 256)]
            values.extend(integer_units(x, 10**9) for x in terms)
            values.extend(integer_units(x, 256) for x in cutoffs)
            weight = "true" if "--beta-weight" in args else "false"
            fields = [*map(str, values), weight, str(idx), str(option_line),
                      str(integer_units(volume, 10**9))]
            rows.append("(.cell ⟨" + ", ".join(fields) + "⟩)")
        name = f"run{idx:03}"
        out.extend([f"def {name} : Table := {balanced(rows)}", ""])
        blocks.append(name)
        count += len(rows)
    if len(blocks) != 104 or count != 2019:
        raise ValueError(f"Unexpected record count: {len(blocks)}, {count}")
    out.extend([f"def records : Table := {balanced(blocks)}", "",
                "set_option maxRecDepth 16384 in",
                "set_option maxHeartbeats 12000000 in",
                "theorem records_checked : records.first = 43*256 ∧ records.last = 4600*256 ∧",
                "    records.check = true := by decide +kernel", "",
                "theorem sectionFourCoverage (k : Nat) (lo : 43*256 ≤ k) (hi : k < 4600*256) :",
                "    ∃ c, records.contains c ∧ c.lo ≤ k ∧ k+1 ≤ c.hi ∧ c.Valid :=",
                "  records.covers records_checked.2.2 k (records_checked.1.symm ▸ lo)",
                "    (records_checked.2.1.symm ▸ hi)", "", "end SectionFour", ""])
    return "\n".join(out)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare the checked-in table to the run logs")
    check = parser.parse_args().check
    path = HERE / "SectionFourRows.lean"
    expected = generate()
    if check:
        if path.read_text() != expected:
            raise SystemExit("SectionFourRows.lean differs from its source records")
    else:
        path.write_text(expected)
