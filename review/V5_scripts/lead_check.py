"""Lead's check of V5 phase-1 results (res/*.jsonl): coverage, signs, directions, and that the 'log*' fields
really are the values in the final-code replay logs (rerun/NNN.log)."""
import glob, json, os, re

HERE = os.path.dirname(os.path.abspath(__file__))
# In the repository this folder is review/V5_scripts and the replay logs are review/replay.
RERUN = os.path.join(HERE, "..", "replay")
if not os.path.isdir(RERUN):
    RERUN = r"e:\code\chen\chen-claude-team\review_1plus2\rerun"
CELL = re.compile(r"^\[([\d.]+),([\d.]+)\] logz=\S+ logy=\S+ K_-=\s*\d+ Vlo=(\S+) lower=(\S+) half-upper=(\S+) "
                  r"squares=(\S+) end=(\S+) switch budget=(\S+)")
TH = re.compile(r"^  theta=(\S+) cutoff=(\S+) main<=(\S+) remainder<=(\S+) endpoint<=(\S+) net>=(\S+)")

cells = []
for path in sorted(glob.glob(os.path.join(HERE, "res", "*.jsonl"))):
    idx = os.path.basename(path)[:3]
    log = {}
    cur = None
    for line in open(os.path.join(RERUN, f"{idx}.log"), encoding="utf-8"):
        m = CELL.match(line)
        if m:
            cur = (m.group(1), m.group(2))
            log[cur] = {"v": m.group(3), "lower": m.group(4), "half": m.group(5), "budget": m.group(8), "th": {}}
            continue
        m = TH.match(line)
        if m and cur:
            log[cur]["th"][m.group(1)] = {"cutoff": m.group(2), "main": m.group(3), "rem": m.group(4), "net": m.group(6)}
    n_log = len(log)
    rows = [json.loads(l) for l in open(path, encoding="utf-8") if l.strip()]
    seen = set()
    for r in rows:
        key = (r["a"], r["b"])
        assert key in log, (idx, key)
        assert key not in seen, (idx, key)
        seen.add(key)
        L = log[key]
        for f in ("v", "lower", "half", "budget"):
            assert abs(float(L[f]) - r["log" + f]) < 1e-12, (idx, key, f)
        assert set(t["theta"] for t in r["th"]) == set(L["th"]), (idx, key)
        for t in r["th"]:
            Lt = L["th"][t["theta"]]
            for f in ("main", "rem", "net", "cutoff"):
                assert abs(float(Lt[f]) - t["log" + f]) < 1e-12, (idx, key, t["theta"], f)
        cells.append((idx, r))
    assert len(seen) == n_log, (idx, len(seen), n_log)

print(f"cells: {len(cells)}")
best = [(max(t["net"] for t in r["th"]), max(t["lognet"] for t in r["th"]), idx, r["a"], r["b"]) for idx, r in cells]
print("cells with V5 best net <= 0:", [b for b in best if b[0] <= 0])
mn = min(best)
print(f"min V5 best net: {mn[0]:.6f} at {mn[2]} [{mn[3]},{mn[4]}] (log best {mn[1]:.6f})")
gain = [b[0] - b[1] for b in best]
print(f"V5 best net minus log best net: min {min(gain):.6f} max {max(gain):.6f}")
entries = [(idx, r, t) for idx, r in cells for t in r["th"]]
print(f"(cell, theta) entries: {len(entries)}; V5 net < 0: {sum(t['net'] < 0 for _, _, t in entries)}")
chk = {
    "Vlo: log <= V5": sum(r["logv"] <= r["v"] for _, r in cells),
    "lower: log <= V5": sum(r["loglower"] <= r["lower"] for _, r in cells),
    "budget: log <= V5": sum(r["logbudget"] <= r["budget"] for _, r in cells),
    "half-upper: log >= V5": sum(r["loghalf"] >= r["half"] for _, r in cells),
}
for k, v in chk.items():
    print(f"{k}: {v}/{len(cells)}")
print(f"main: log >= V5 in {sum(t['logmain'] >= t['main'] for _, _, t in entries)}/{len(entries)} entries")
print(f"cutoff equal in {sum(t['logcutoff'] == t['cutoff'] for _, _, t in entries)}/{len(entries)} entries")
rem_lt = [t for _, _, t in entries if t["rem"] < t["logrem"]]
print(f"rem: V5 < log in {len(rem_lt)} entries; max abs diff {max((t['logrem'] - t['rem'] for t in rem_lt), default=0):.2e}; "
      f"max rel {max(((t['logrem'] - t['rem']) / t['logrem'] for t in rem_lt), default=0):.3f}")
big = max(entries, key=lambda e: e[2]["logrem"])
print(f"largest log remainder in phase 1: {big[2]['logrem']:.6f} at {big[0]} [{big[1]['a']},{big[1]['b']}] theta {big[2]['theta']}, "
      f"V5 rem {big[2]['rem']:.6f}")
