import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import json, re, time
from parselog import parse, cmd
from cell import compute_cell
n = sys.argv[1]
only = sys.argv[2] if len(sys.argv) > 2 else None   # 'min' = only subset
R = 'e:/code/chen/chen-claude-team/review_1plus2/rerun/'
cells = parse(R + n + '.log'); cm = cmd(R + n + '.log')
gs = re.search(r'--grid-step ([\d.]+)', cm); h = float(gs.group(1)) if gs else .125
out = 'res/%s.jsonl' % n
done = set()
if os.path.exists(out):
    for ln in open(out):
        done.add(json.loads(ln)['i'])
# subset selection
idxs = list(range(len(cells)))
if only == 'min':
    # min-net cell (by best theta), first, last
    def bestnet(c): return max(t['net'] for t in c['th'])
    mi = min(idxs, key=lambda i: bestnet(cells[i]))
    idxs = sorted(set([0, len(cells) - 1, mi]))
f = open(out, 'a')
for i in idxs:
    if i in done: continue
    c = cells[i]
    t0 = time.time()
    r = compute_cell(c, h)
    o = r['ord']
    rec = dict(i=i, cmd=n, a=c['a'], b=c['b'], h=h, sec=time.time() - t0, v=r['v'], logv=c['Vlo'], lower=o['lower'], loglower=c['lower'],
               half=o['half'], loghalf=c['half'], sq=o['squares'], logsq=c['squares'], budget=o['budget'], logbudget=c['budget'],
               M1=r['M1'], M0=r['M0'], th=[])
    for t in r['th']:
        L = t['log']
        rec['th'].append(dict(theta=t['theta'], main=t['main'], logmain=L['main'], rem=t['rem'], logrem=L['rem'], net=t['net'], lognet=L['net'],
                              Tps=t['Tps'], ext=t['ext'], cutoff=t['cutoff'], logcutoff=L['cutoff'], split=t['split']))
    f.write(json.dumps(rec) + '\n'); f.flush()
