import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from lib import *
P=table(); g=1.0/(P.astype('float64')-1)
for L in (15,17,18,19):
    i=int(np.searchsorted(P,exp(L),side='right'))
    pr=exp(float(np.sum(np.log1p(-g[:i]))))
    print(L,pr,pr*L)
print(vlo(94.0)*94, vlo(18.125)*18.125, vlo(344.)*344)
