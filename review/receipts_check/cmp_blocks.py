"""Per command: how many cells have a byte-identical full block (cell line + all theta lines) in the receipt,
and which components moved between the receipt and the final-code rerun."""
import os, re

REPO_CERT = r"e:\code\chen-1plus2-grh\certificate"
RERUN = r"e:\code\chen\chen-claude-team\review_1plus2\rerun"
cov = open(os.path.join(REPO_CERT, "COVERAGE.md"), encoding="utf-8").read()
rows = re.findall(r"^\| \\\(\[([\d.]+),([\d.]+)\]\\\) \| (\d+) \| \\\(([\d.]+)\\\) \| \[[^\]]*\]\(([^)]+)\) \|$", cov, re.M)
cell_re = re.compile(r"^\[([\d.]+),([\d.]+)\] ")
kv = re.compile(r"(\w[\w-]*)(<=|>=|=)\s*(-?[\d.]+)")


def blocks(path):
    raw = open(path, "rb").read()
    txt = raw.decode("utf-16") if raw[:2] in (b"\xff\xfe", b"\xfe\xff") else raw.decode("utf-8")
    out, cur = {}, None
    for line in txt.splitlines():
        m = cell_re.match(line)
        if m:
            cur = (m.group(1), m.group(2))
            out.setdefault(cur, [])
            out[cur].append(line)
        elif line.startswith("  theta=") and cur is not None:
            out[cur].append(line)
    return out


moved = {}
tot_same = tot = 0
for idx, (a, b, n, lm, logname) in enumerate(rows):
    rec = blocks(os.path.join(REPO_CERT, logname))
    rr = blocks(os.path.join(RERUN, f"{idx:03d}.log"))
    same = 0
    for k, lines in rr.items():
        tot += 1
        r = rec.get(k, [])[: len(lines)]
        if r == lines:
            same += 1
            continue
        for l1, l2 in zip(r, lines):
            d1, d2 = dict((x[0], x[2]) for x in kv.findall(l1)), dict((x[0], x[2]) for x in kv.findall(l2))
            for key in d2:
                if d1.get(key) != d2[key]:
                    moved.setdefault(key, set()).add(idx)
    tot_same += same
    if same != len(rr):
        print(f"{idx:3d} [{a},{b}] identical blocks {same}/{len(rr)}")
print(f"total identical cell blocks: {tot_same}/{tot}")
for k, v in sorted(moved.items()):
    print(f"component '{k}' differs in commands: {sorted(v)}")
