"""Replay the two first-cell comparison commands from the authors' 'First-cell costs' section."""
import os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
CERT = os.path.join(HERE, "work", "certificate")
OUT = os.path.join(HERE, "out")
BASE = ("spectral.py --starts 42.83 --width .17 --z .096 --y .355 --theta {T} --mass-refine 4 --long-upper-ramp .8 "
        "--ordinary-fold 47 --ordinary-level .58 --fold-small 19 --hybrid-spacings --full-conductors --beta-weight "
        "--primitive-moments --prime-spacings --exact-log 19 --split .30 .55 .77 .9 --prime-log-steps 4 "
        "--complementary-ramp .8 --separate-levels")
jobs = [
    ("firstcell_9levels", BASE.format(T=".300 .315 .330 .345 .360 .375 .390 .405 .420")),
    ("firstcell_17levels", BASE.format(T=".300 .315 .330 .3375 .345 .3525 .360 .3675 .375 .3825 .390 .3975 .405 .4125 .420 .4275 .435")),
]


def run(job):
    name, cmd = job
    t = time.time()
    p = subprocess.run([sys.executable, "-B"] + cmd.split(), cwd=CERT, capture_output=True, text=True)
    with open(os.path.join(OUT, name + ".txt"), "w", encoding="utf-8") as f:
        f.write(f"> python -B {cmd}\n{p.stdout}")
        if p.stderr:
            f.write("--- stderr ---\n" + p.stderr)
        f.write(f"--- rc={p.returncode} elapsed={time.time()-t:.1f}s\n")
    return name, p.returncode, time.time() - t


with ThreadPoolExecutor(2) as ex:
    for name, rc, sec in ex.map(run, jobs):
        print(f"{name} rc={rc} {sec:.1f}s", flush=True)
