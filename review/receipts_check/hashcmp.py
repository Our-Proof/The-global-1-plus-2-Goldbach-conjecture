"""Compare repo files with the review snapshot, the release zip, and the live codex-1plus2 dir."""
import hashlib, os, sys, zipfile

REPO = r"e:\code\chen-1plus2-grh"
SNAP = r"e:\code\chen\chen-claude-team\review_1plus2\snapshot"
LIVE = r"e:\code\chen\codex-1plus2"


def h(path):
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def hb(b):
    return hashlib.sha256(b).hexdigest()


pairs = []  # (repo relative path, snapshot path)
for name in sorted(os.listdir(os.path.join(REPO, "certificate"))):
    pairs.append((f"certificate/{name}", os.path.join(SNAP, name)))
for name in sorted(os.listdir(os.path.join(REPO, "tail"))):
    pairs.append((f"tail/{name}", os.path.join(SNAP, "paper", "tail", name)))
for name in ["Chen_under_GRH.tex", "finite-proof.tex", "tail-proof.tex", "Chen_under_GRH.pdf",
             "verification.txt", "README.md"]:
    pairs.append((name, os.path.join(SNAP, "paper", name)))

same = diff = missing = 0
for rel, sp in pairs:
    rp = os.path.join(REPO, rel)
    if not os.path.exists(sp):
        print("NOT IN SNAPSHOT:", rel)
        missing += 1
        continue
    if h(rp) == h(sp):
        same += 1
    else:
        diff += 1
        print("DIFFERS from snapshot:", rel)
print(f"repo vs snapshot: same={same} differ={diff} not-in-snapshot={missing}")

# release zip inside snapshot vs repo
zp = os.path.join(SNAP, "paper", "Chen_under_GRH_source_and_certificate.zip")
with zipfile.ZipFile(zp) as z:
    names = [n for n in z.namelist() if not n.endswith("/")]
    zs = zd = 0
    repo_files = set()
    for root, _, files in os.walk(REPO):
        if ".git" in root.split(os.sep) or os.sep + "review" in root:
            continue
        for f in files:
            repo_files.add(os.path.relpath(os.path.join(root, f), REPO).replace("\\", "/"))
    zip_rel = set()
    for n in names:
        rel = n.split("/", 1)[1] if "/" in n and not os.path.exists(os.path.join(REPO, n)) else n
        zip_rel.add(rel)
        rp = os.path.join(REPO, rel)
        if os.path.exists(rp) and h(rp) == hb(z.read(n)):
            zs += 1
        else:
            zd += 1
            print("ZIP entry not matched in repo:", n)
    print(f"zip vs repo: zip entries={len(names)} matched={zs} unmatched={zd}")
    extra = sorted(repo_files - zip_rel - {".gitignore"})
    print("repo files not from zip:", extra)

# live codex dir: has the release zip changed since the snapshot?
lz = os.path.join(LIVE, "paper", "Chen_under_GRH_source_and_certificate.zip")
if os.path.exists(lz):
    print("live zip same as snapshot zip:", h(lz) == h(zp), os.path.getmtime(lz))
else:
    print("live zip missing")
live_diff = []
for name in sorted(os.listdir(SNAP)):
    sp = os.path.join(SNAP, name)
    lp = os.path.join(LIVE, name)
    if os.path.isfile(sp):
        if not os.path.exists(lp):
            live_diff.append(("gone", name))
        elif h(sp) != h(lp):
            live_diff.append(("changed", name))
new = [n for n in os.listdir(LIVE) if not os.path.exists(os.path.join(SNAP, n))]
print("live vs snapshot top-level changes:", live_diff)
print("new in live:", new)
