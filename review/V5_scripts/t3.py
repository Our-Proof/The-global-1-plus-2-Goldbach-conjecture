import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np, main as M
a=980.; b=1000.
Zl=94.;Yl=323.
for wf in (2e-4,5e-4,1e-3):
    print(wf, M.masses(a,b,Zl,Yl,wf*a)[:2])
# continuum: sum over q,r of (1/(qr)) * 2L*Phi, Phi=(P(U)-P(r))/U^2 ~ 1/(2logU) - (r/U)^2/(2 log r)
L=a
n=1500
al=np.linspace(Zl/L,Yl/L,n+1); alm=(al[1:]+al[:-1])/2; da=al[1]-al[0]
tot=0
for x in alm:
    bmax=(1-x)/2
    be=np.linspace(Yl/L,bmax,n+1); bm=(be[1:]+be[:-1])/2; db=be[1]-be[0]
    U=1-x-bm   # log U /L
    f=1/U - (np.exp(2*(bm-U)*L))*(1/(bm))
    tot+=np.sum(f/bm)*db/x*da
print('continuum M1',tot)
