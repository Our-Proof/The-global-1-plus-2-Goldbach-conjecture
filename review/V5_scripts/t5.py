import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import re
from parselog import parse, cmd
from cell import compute_cell
R='e:/code/chen/chen-claude-team/review_1plus2/rerun/'
n=sys.argv[1]; i=int(sys.argv[2])
cells=parse(R+n+'.log'); c=cells[i]
r=compute_cell(c,.125)
for t in r['th']:
    L=t['log']
    princ=t['main']-t['ext']
    print(c['a'],t['theta'],'mine main %.6f = princ %.6f + ext %.6f; log main %.6f; log-princ %.6f'%(t['main'],princ,t['ext'],L['main'],L['main']-princ))
