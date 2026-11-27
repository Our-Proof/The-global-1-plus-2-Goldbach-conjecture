"""Cell-by-cell comparison of the repo's certificate logs (receipts) with the final-code rerun logs."""
import os, re
from fractions import Fraction

REPO_CERT = r"e:\code\chen-1plus2-grh\certificate"
RERUN = r"e:\code\chen\chen-claude-team\review_1plus2\rerun"

cov = open(os.path.join(REPO_CERT, "COVERAGE.md"), encoding="utf-8").read()
rows = re.findall(r"^\| \\\(\[([\d.]+),([\d.]+)\]\\\) \| (\d+) \| \\\(([\d.]+)\\\) \| \[[^\]]*\]\(([^)]+)\) \|$", cov, re.M)
assert len(rows) == 105, len(rows)

cell_re = re.compile(r"^\[([\d.]+),([\d.]+)\] ")
net_re = re.compile(r"net>=(-?[\d.]+)")


def parse(path):
    raw = open(path, "rb").read()
    txt = raw.decode("utf-16") if raw[:2] in (b"\xff\xfe", b"\xfe\xff") else raw.decode("utf-8", "replace")
    cells, cur = [], None
    for line in txt.splitlines():
        m = cell_re.match(line)
        if m:
            cur = [m.group(1), m.group(2), None, line]
            cells.append(cur)
            continue
        m = net_re.search(line)
        if m and cur is not None and line.startswith("  theta="):
            v = Fraction(m.group(1))
            cur[2] = v if cur[2] is None else max(cur[2], v)
    return cells, txt


def width_from_label(a, b):
    return float(b) - float(a)


tot_cells = identical_logs = 0
worse = []  # receipt net > rerun net
missing = []
summary = []
for idx, (a, b, n, logged_min, logname) in enumerate(rows):
    rec_cells, rec_txt = parse(os.path.join(REPO_CERT, logname))
    rr_cells, rr_txt = parse(os.path.join(RERUN, f"{idx:03d}.log"))
    # rerun cells are exactly the cells of the closed range (PASS line checked before)
    rr = {(c[0], c[1]): c for c in rr_cells}
    rec = {}
    for c in rec_cells:
        rec.setdefault((c[0], c[1]), c)  # first occurrence
    nrr = len(rr_cells)
    tot_cells += nrr
    same_lines = 0
    for key, c in rr.items():
        r = rec.get(key)
        if r is None:
            missing.append((idx, key))
            continue
        if r[3] == c[3]:
            same_lines += 1
        if r[2] is None or c[2] is None:
            missing.append((idx, key, "no net"))
            continue
        if r[2] > c[2]:
            worse.append((idx, key, float(r[2]), float(c[2])))
    rr_min = min(c[2] for c in rr_cells)
    rec_min_in_range = min((rec[k][2] for k in rr if k in rec and rec[k][2] is not None), default=None)
    summary.append((idx, a, b, int(n), nrr, logged_min, rec_min_in_range, rr_min, same_lines))

print(f"cells in rerun: {tot_cells}")
print(f"cells missing from receipts: {len(missing)} {missing[:10]}")
print(f"cells where receipt net > final-code net: {len(worse)}")
for w in worse[:40]:
    print("  ", w)
cnt_mismatch = [s for s in summary if s[3] != s[4]]
print("cell-count mismatches (table vs rerun):", cnt_mismatch)
logged_mismatch = [s for s in summary if s[6] is not None and abs(float(s[6]) - float(s[5])) > 5e-10]
print("table 'logged minimum' != receipt min over the range:", [(s[0], s[1], s[2], s[5], float(s[6])) for s in logged_mismatch])
full_same = sum(1 for s in summary if s[8] == s[4])
print(f"commands whose every cell line (params+ordinary part) matches the receipt: {full_same}/105")
with open(os.path.join(os.path.dirname(__file__), "out", "log_compare.tsv"), "w") as f:
    f.write("idx\ta\tb\tcells_table\tcells_rerun\tlogged_min_table\treceipt_min\trerun_min\tcell_lines_identical\n")
    for s in summary:
        f.write("\t".join(str(x) if not isinstance(x, Fraction) else f"{float(x):.9f}" for x in s) + "\n")
