import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import re, time, pickle
from parselog import parse, cmd
from cell import compute_cell
import fold as FD
R='e:/code/chen/chen-claude-team/review_1plus2/rerun/'
n=sys.argv[1]; i=int(sys.argv[2])
cells=parse(R+n+'.log'); c=cells[i]
t0=time.time()
fo=FD.Ftable(.125); print('Ftable',time.time()-t0,'kcrit',fo[2],flush=True)
r=compute_cell(c,.125,fold=fo,ds=True)
o=r['ord']
print(c['a'],c['b'],'budget',o['budget'],c['budget'])
for t in r['th']:
    L=t['log']
    print(' th',t['theta'],'main %.6f/%.6f rem %.3e/%.3e net %.6f/%.6f'%(t['main'],L['main'],t['rem'],L['rem'],t['net'],L['net']),t['split'],flush=True)
print(time.time()-t0)
