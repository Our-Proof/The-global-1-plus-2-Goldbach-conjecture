import re
from fractions import Fraction

HDR = re.compile(r"\[([\d.]+),([\d.]+)\] logz=([\d.]+) logy=([\d.]+) K_-=\s*(\d+) Vlo=([\d.]+) lower=([\d.]+) half-upper=([\d.]+) squares=([\d.]+) end=([\d.]+) switch budget=([-\d.]+)")
TH = re.compile(r"theta=([\d.]+) cutoff=([\d.]+) main<=([-\d.]+) remainder<=([-\d.]+) endpoint<=([-\d.]+) net>=([-\d.]+)")


def parse(path):
    cells = []
    cur = None
    for ln in open(path, encoding="utf-8"):
        m = HDR.search(ln)
        if m:
            g = m.groups()
            cur = dict(a=g[0], b=g[1], logz=float(g[2]), logy=float(g[3]), Km=int(g[4]), Vlo=float(g[5]),
                       lower=float(g[6]), half=float(g[7]), squares=float(g[8]), end=float(g[9]), budget=float(g[10]), th=[])
            cells.append(cur)
            continue
        m = TH.search(ln)
        if m and cur is not None:
            g = m.groups()
            cur["th"].append(dict(theta=g[0], cutoff=float(g[1]), main=float(g[2]), rem=float(g[3]), endp=float(g[4]), net=float(g[5])))
    return cells


def cmd(path):
    for ln in open(path, encoding="utf-8"):
        if ln.startswith(">"):
            return ln[2:].strip()
