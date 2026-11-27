import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np, math
from parselog import parse
import fold as FD, main as M
from lib import *
from ordinary import run_dp
R='e:/code/chen/chen-claude-team/review_1plus2/rerun/'
c=parse(R+'081.log')[1]
h=.125; a=133.125; b=133.25
fo=FD.Ftable(h)
kp=435; Zs=(kp-1)//3
Mm=FD.forward_masses(h,kp,Zs)
c0,ch,c1,d1=FD.fold_sums(Mm,fo[0],fo[1],fo[2],kp,h,a)
E=int(np.argmax(c0)); print('worst E',E,'c0',c0[E],'ch',ch[E],'c1',c1[E],'d1',d1[E], 'min c0',c0.min())
# unfolded
v=vlo(c['logz'])
K=kp+5
snapZ,snaps=run_dp(a,b,h,round(c['logz']/h),[Zs],K)
sn=snaps[Zs]
print('unfolded C0*exp(-a/2)=',sn['U'][0.0][kp]*math.exp(kp*h-a/2),'Chalf hat',sn['U'][0.5][kp],'C1',sn['U'][1.0][kp])
Yl=c['logy'];Zl=c['logz']
B=b+M.DELTA
tot,T0,T1,ch_=M.best_zero(Yl,(B-Zl)/2,b,kp*h)
print('T0',T0,'T1',T1,'kh',kp*h,'choice',ch_)
print('pref',2*a/v)
