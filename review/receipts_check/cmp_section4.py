"""Check section-4/ against the reviewed snapshot and this review's replay (run inside the repository).

1. Each section-4/verifier/*.py has the SHA-256 prefix recorded in review/snapshot_hashes.txt
   (line endings normalised to LF, as in the snapshot).
2. section-4/runs/NNN.log equals review/replay/NNN.log for NNN = 001..104 (line endings normalised).
3. Line k of section-4/commands.txt is the command in the first line of runs/k.log.
Nothing is written.
"""
import hashlib
import os

HERE = os.path.dirname(os.path.abspath(__file__))
S4 = os.path.join(HERE, "..", "..", "section-4")
REVIEW = os.path.join(HERE, "..")


def lf(path):
    return open(path, "rb").read().replace(b"\r\n", b"\n")


hashes = {}
for line in open(os.path.join(REVIEW, "snapshot_hashes.txt"), encoding="utf-8"):
    if line.strip():
        prefix, name = line.split()
        hashes[name] = prefix.lower()

ok = 0
for f in sorted(os.listdir(os.path.join(S4, "verifier"))):
    if not f.endswith(".py"):
        continue
    digest = hashlib.sha256(lf(os.path.join(S4, "verifier", f))).hexdigest()
    if f not in hashes:
        print(f"verifier/{f}: not in snapshot_hashes.txt")
    elif digest.startswith(hashes[f]):
        ok += 1
    else:
        print(f"verifier/{f}: DIFFERS from the reviewed snapshot")
print(f"verifier sources matching the reviewed snapshot: {ok}")

runs = sorted(n for n in os.listdir(os.path.join(S4, "runs")) if n.endswith(".log"))
same = [n for n in runs if lf(os.path.join(S4, "runs", n)) == lf(os.path.join(REVIEW, "replay", n))]
print(f"runs identical to review/replay: {len(same)}/{len(runs)}")

cmds = open(os.path.join(S4, "commands.txt"), encoding="utf-8").read().splitlines()
bad = [k for k, c in enumerate(cmds, start=1)
       if open(os.path.join(S4, "runs", f"{k:03d}.log"), encoding="utf-8").readline().strip() != "> " + c]
print(f"commands.txt lines: {len(cmds)}; lines not matching their run header: {bad}")
