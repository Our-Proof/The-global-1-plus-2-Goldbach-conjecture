"""Replay all 2,020 finite cells with the verifier in ../section-4/verifier and compare with the records.

Commands: first_cell_command.txt (run 000, the cell [42.83,43]) followed by the 104 lines of
../section-4/commands.txt (runs 001-104). Nothing is written inside section-4.

Usage:
    python -B replay_all.py WORKERS [OUTDIR]        # default OUTDIR: replay_check
    python -B replay_all.py WORKERS OUTDIR 0 95     # only the listed run numbers

Each run writes OUTDIR/NNN.log in the same format as replay/NNN.log. At the end every new log is
compared with replay/NNN.log, ignoring the 'elapsed' timing lines and line endings.
"""
import concurrent.futures as cf
import os
import re
import shlex
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
VERIFIER = os.path.join(HERE, "..", "section-4", "verifier")
RECORDED = os.path.join(HERE, "replay")
PY = sys.executable


def commands():
    first = open(os.path.join(HERE, "first_cell_command.txt"), encoding="utf-8").read().strip()
    rest = open(os.path.join(HERE, "..", "section-4", "commands.txt"), encoding="utf-8").read().splitlines()
    cmds = [first] + [c.strip() for c in rest if c.strip()]
    assert len(cmds) == 105 and all(c.startswith("python -B spectral.py --cover ") for c in cmds)
    return cmds


def run(idx, cmd, out):
    args = shlex.split(cmd)
    a, b = re.search(r"--cover (\S+) (\S+)", cmd).groups()
    t0 = time.time()
    p = subprocess.run([PY, "-B", "spectral.py"] + args[3:], cwd=VERIFIER, capture_output=True, text=True)
    dt = time.time() - t0
    with open(os.path.join(out, f"{idx:03d}.log"), "w", encoding="utf-8") as f:
        f.write("> " + cmd + "\n" + p.stdout + p.stderr + f"\nexit {p.returncode}\n")
    passline = [ln for ln in p.stdout.splitlines() if ln.startswith("PASS")]
    mm = re.search(r"Minimum margin (\S+)\.", passline[-1]) if passline else None
    return idx, a, b, p.returncode, (mm.group(1) if mm else "NA"), round(dt, 1)


def normalised(path):
    with open(path, encoding="utf-8") as f:
        return [ln.rstrip("\r\n") for ln in f if not ln.startswith("elapsed ")]


def main():
    workers = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    out = os.path.join(HERE, sys.argv[2] if len(sys.argv) > 2 else "replay_check")
    only = {int(x) for x in sys.argv[3:]}
    os.makedirs(out, exist_ok=True)
    cmds = list(enumerate(commands()))
    if only:
        cmds = [(i, c) for i, c in cmds if i in only]
    print(f"{len(cmds)} commands, {workers} workers, output {out}", flush=True)
    rows = []
    with cf.ThreadPoolExecutor(workers) as ex:
        for fu in cf.as_completed([ex.submit(run, i, c, out) for i, c in cmds]):
            rows.append(fu.result())
            print("\t".join(map(str, rows[-1])), flush=True)
    rows.sort()
    with open(os.path.join(out, "SUMMARY.tsv"), "w", encoding="utf-8") as f:
        f.write("idx\ta\tb\trc\tmin_margin\tsec\n")
        for r in rows:
            f.write("\t".join(map(str, r)) + "\n")
    bad = [r for r in rows if r[3] != 0 or r[4] == "NA"]
    same = sum(normalised(os.path.join(out, f"{r[0]:03d}.log")) == normalised(os.path.join(RECORDED, f"{r[0]:03d}.log"))
               for r in rows)
    print(f"DONE {len(rows)} commands, failures {len(bad)}, identical to replay/: {same}/{len(rows)}", flush=True)


if __name__ == "__main__":
    main()
