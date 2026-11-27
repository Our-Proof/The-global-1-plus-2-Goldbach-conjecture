"""Re-run every command recorded in verification.txt (old and 10:22 versions) on a copy of the repo."""
import os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
W = os.path.join(HERE, "work")
CERT = os.path.join(W, "certificate")
OUT = os.path.join(HERE, "out")
os.makedirs(OUT, exist_ok=True)

ORD = "ordinary.py --starts 42.83 --width .17 --z-rates .096 --y-rates .355 --level .58 --beta-weight --ordinary-fold 47"
jobs = [
    ("check_coverage", CERT, "check_coverage.py"),
    ("check_primitive", CERT, "check_primitive.py"),
    ("tail_rosser", W, "tail/rosser_weights.py"),
    ("tail_interval", W, "tail/interval_product.py"),
    ("tail_budget", W, "tail/halfline_budget.py"),
    ("replay_first", CERT, "spectral.py --cover 42.83 43 --width .17 --z .096 --y .355 --theta .300 .315 .3375 .3525 --mass-refine 4 --long-upper-ramp .8 --fold-small 19 --full-conductors --split .30 .55 .77 .9 --ordinary-pruned --ordinary-pruned-min-log 10 --ordinary-primitive --ordinary-fold 47 --ordinary-level .58 --hybrid-spacings --beta-weight --primitive-moments --exact-log 19 --prime-spacings --prime-log-steps 4 --complementary-ramp .8 --separate-levels"),
    ("replay_smallest", CERT, "spectral.py --cover 140.75 141 --width .25 --z .096 --y .3345 --theta .413 .416 .419 --split .54 .8 --prime-log-steps 4 --double-smooth --fold-small 19 --exact-log 19"),
    ("ord_base", CERT, ORD),
    ("ord_pruned", CERT, ORD + " --ordinary-pruned --ordinary-pruned-min-log 10"),
    ("ord_primitive", CERT, ORD + " --ordinary-primitive"),
    ("ord_both", CERT, ORD + " --ordinary-pruned --ordinary-pruned-min-log 10 --ordinary-primitive"),
]


def run(job):
    name, cwd, cmd = job
    t = time.time()
    p = subprocess.run([sys.executable, "-B"] + cmd.split(), cwd=cwd, capture_output=True, text=True)
    with open(os.path.join(OUT, name + ".txt"), "w", encoding="utf-8") as f:
        f.write(f"> python -B {cmd}\n{p.stdout}")
        if p.stderr:
            f.write("--- stderr ---\n" + p.stderr)
        f.write(f"--- rc={p.returncode} elapsed={time.time()-t:.1f}s\n")
    return name, p.returncode, time.time() - t


with ThreadPoolExecutor(6) as ex:
    for name, rc, sec in ex.map(run, jobs):
        print(f"{name:16s} rc={rc} {sec:7.1f}s", flush=True)
