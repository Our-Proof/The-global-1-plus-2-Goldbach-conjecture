import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import sys,time,math
from fractions import Fraction
from parselog import *
from ordinary import *
n=sys.argv[1]; idx=int(sys.argv[2]) if len(sys.argv)>2 else 0
R='e:/code/chen/chen-claude-team/review_1plus2/rerun/'
cells=parse(R+n+'.log'); c=cells[idx]; cm=cmd(R+n+'.log')
import re
gs=re.search(r'--grid-step ([\d.]+)',cm); h=float(gs.group(1)) if gs else .125
a=float(c['a']); b=float(c['b'])
Z=round(c['logz']/h); Y=round(c['logy']/h)
t0=time.time()
v=vlo(c['logz']); print('Vlo',v,c['Vlo'])
K=max(c['Km'], int(0.6*a/h)+2)
snapZ,_=run_dp(a,b,h,Z,[],K)
o=ordinary(a,b,h,Z,Y,c['Km'],snapZ,v)
print('lower',o['lower'],c['lower'],'Tlow',o['Tlow'],'cost',o['lowcost'])
print('half',o['half'],c['half'],o['half_parts'])
print('sq',o['squares'],'end',o['end'],'budget',o['budget'],c['budget'],time.time()-t0)
