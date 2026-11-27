import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np, main as M
a=980.; b=980.
Zl=94.;Yl=323.
L=a
# direct discretised sum of exact formula using midpoints (no bounds)
from math import log
n=3000
q=np.linspace(Zl,Yl,n+1); qm=(q[1:]+q[:-1])/2; dq=q[1]-q[0]
tot=0; tot_nosub=0
for lq in qm:
    rmax=(L-lq)/2
    r=np.linspace(Yl,rmax,n+1); rm=(r[1:]+r[:-1])/2; dr=r[1]-r[0]
    logU=L-lq-rm
    phi=1/(2*logU)-np.exp(2*rm-2*logU)/(2*rm)
    tot+=np.sum(phi*2*L/ (1.0))*dr*dq   # integral of dlq dlr * 2L*phi
    tot_nosub+=np.sum(2*L/(2*logU))*dr*dq
# note sum over primes 1/(qr) -> dlq/lq * dlr/lr
tot=0
for lq in qm:
    rmax=(L-lq)/2
    r=np.linspace(Yl,rmax,n+1); rm=(r[1:]+r[:-1])/2; dr=r[1]-r[0]
    logU=L-lq-rm
    phi=1/(2*logU)-np.exp(2*rm-2*logU)/(2*rm)
    tot+=np.sum(2*L*phi/rm)*dr*dq/lq
print(tot)
print(M.masses(a,b,Zl,Yl,.0002*a)[0])
