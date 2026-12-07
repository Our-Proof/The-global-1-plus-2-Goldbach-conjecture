"""Audit the Section 4 records, or rerun the sieve with the recorded parameters."""

import argparse
from decimal import Decimal
from fractions import Fraction
from pathlib import Path
import re
import shlex
import subprocess
import sys


HERE = Path(__file__).resolve().parent
HEADER = re.compile(r"^\[([\d.]+),([\d.]+)\] .* switch budget=(-?[\d.]+)$")
OPTION = re.compile(r"^  theta=\S+ cutoff=\S+ main<=([\d.]+) remainder<=([\d.]+) "
                    r"endpoint<=([\d.]+) net>=(-?[\d.]+)(?: .*)?$")


def check_output(lines, args):
    """Match each printed cell to its exact rational interval and check its margin."""
    start, end = map(Fraction, args[4:6])
    width = Fraction(args[args.index("--width") + 1])
    if width <= 0 or end <= start:
        raise ValueError("Invalid interval or width")
    index = 0
    left = start
    cells = []
    while left < end:
        right = min(left + width, end)
        match = HEADER.fullmatch(lines[index])
        # spectral.py formats labels to three decimals; endpoints come from the parameters.
        labels = (f"{float(left):.3f}", f"{float(right):.3f}")
        if not match or match.group(1, 2) != labels:
            raise ValueError(f"Missing or misplaced cell [{left}, {right}]")
        budget = Decimal(match[3])
        index += 1
        reported = []
        rounded = []
        while index < len(lines) and (option := OPTION.fullmatch(lines[index])):
            main, remainder, endpoint, net = map(Decimal, option.groups())
            conservative = budget - main - remainder - endpoint
            # The lower budget and all three upper terms are rounded outward to
            # nine decimal places. The net is rounded down after subtraction.
            if not conservative <= net < conservative + Decimal("0.000000004"):
                raise ValueError(f"Inconsistent net and printed terms on [{left}, {right}]")
            reported.append(net)
            rounded.append(conservative)
            index += 1
        if not rounded or max(rounded) <= 0 or max(reported) <= 0:
            raise ValueError(f"Missing positive lower bound on [{left}, {right}]")
        cells.append((left, right, max(rounded), max(reported)))
        left = right
    minimum = min(row[3] for row in cells)
    expected = f"PASS [{args[4]}, {args[5]}] on {len(cells)} closed cells. Minimum margin {minimum:.9f}."
    if lines[index:index + 1] != [expected]:
        raise ValueError(f"Summary mismatch, expected {expected}")
    if len(lines) != index + 2 or not re.fullmatch(r"elapsed [\d.]+s", lines[-1]):
        raise ValueError("Unexpected or incomplete end of verifier output")
    return cells


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", metavar="ID|all", help="recompute one numbered run or all runs")
    replay = parser.parse_args().replay
    commands = (HERE / "commands.txt").read_text(encoding="utf-8").splitlines()
    if replay not in (None, "all"):
        if not replay.isascii() or not replay.isdigit() or not 1 <= int(replay) <= len(commands):
            parser.error(f"choose a run between 1 and {len(commands)}, or all")
        replay = int(replay)
    left = Fraction(43)
    coverage = []
    for number, command in enumerate(commands, 1):
        args = shlex.split(command)
        if args[:4] != ["python", "-B", "spectral.py", "--cover"] or Fraction(args[4]) != left:
            raise ValueError(f"Invalid command or gap before run {number}")
        path = HERE / "runs" / f"{number:03d}.log"
        lines = path.read_text(encoding="utf-8").strip().splitlines()
        if lines[0] != "> " + command or lines[-1] != "exit 0":
            raise ValueError(f"{path.name}: command or exit status mismatch")
        saved = check_output([line for line in lines[1:-1] if line], args)
        if replay in (number, "all"):
            print(f"Recomputing run {number:03d} on [{args[4]}, {args[5]}] ...", flush=True)
            result = subprocess.run([sys.executable, "-B", *args[2:]], cwd=HERE / "verifier",
                                    stdout=subprocess.PIPE, text=True, check=True)
            fresh_lines = result.stdout.strip().splitlines()
            fresh = check_output(fresh_lines, args)
            if fresh != saved or fresh_lines[:-1] != [line for line in lines[1:-1] if line][:-1]:
                raise ValueError(f"Run {number:03d} differs from the recorded calculation")
            print(f"Reproduced run {number:03d}.")
        coverage.extend(saved)
        left = saved[-1][1]
    if len(commands) != 104 or len(coverage) != 2019 or left != 4600:
        raise ValueError("Incomplete Section 4 coverage")
    weakest = min(coverage, key=lambda row: row[2])
    print(f"{len(commands)} runs, {len(coverage)} closed cells covering [43, 4600].")
    print(f"Smallest margin from the four printed bounds: {weakest[2]} "
          f"on [{weakest[0]}, {weakest[1]}].")
    print(f"Smallest reported net lower bound: {min(row[3] for row in coverage)}.")


if __name__ == "__main__":
    main()
