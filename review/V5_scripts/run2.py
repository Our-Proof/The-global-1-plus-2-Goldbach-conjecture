import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import json, re, time
from parselog import parse, cmd
from cell import compute_cell
R = 'e:/code/chen/chen-claude-team/review_1plus2/rerun/'
for n in sys.argv[1:]:
    cells = parse(R + n + '.log'); cm = cmd(R + n + '.log')
    gs = re.search(r'--grid-step ([\d.]+)', cm); h = float(gs.group(1)) if gs else .125
    allmin = min(range(len(cells)), key=lambda i: min(t['net'] for t in cells[i]['th']))
    bestmin = min(range(len(cells)), key=lambda i: max(t['net'] for t in cells[i]['th']))
    for i in sorted(set([allmin, bestmin])):
        c = cells[i]
        r = compute_cell(c, h, splits_opts=((.54, .8), (), (.3, .54, .8), (.25,.5,.75)))
        o = r['ord']
        print(n, i, '[%s,%s]' % (c['a'], c['b']), 'Vlo %.6f/%.6f lower %.6f/%.6f half %.6f/%.6f sq %.2e/%.2e budget %.6f/%.6f M1 %.5f M0 %.5f' % (r['v'], c['Vlo'], o['lower'], c['lower'], o['half'], c['half'], o['squares'], c['squares'], o['budget'], c['budget'], r['M1'], r['M0']), flush=True)
        for t in r['th']:
            L = t['log']
            print('    th %s cut %.3f/%.3f Tps %.5f main %.6f/%.6f (ratio %.4f) rem %.3e/%.3e net %.6f/%.6f' % (t['theta'], t['cutoff'], L['cutoff'], t['Tps'], t['main'], L['main'], L['main'] / t['main'], t['rem'], L['rem'], t['net'], L['net']), flush=True)
