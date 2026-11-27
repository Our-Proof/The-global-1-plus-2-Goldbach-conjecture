import json,glob,sys
rows=[]
for f in sorted(glob.glob('res/*.jsonl')):
    for ln in open(f):
        rows.append(json.loads(ln))
print('cells',len(rows))
flags=[]
neg=[]
per={}
for r in rows:
    # ordinary comparisons
    chk=[('Vlo',r['v'],r['logv'],'lo'),('lower',r['lower'],r['loglower'],'lo'),('budget',r['budget'],r['logbudget'],'lo'),('half',r['half'],r['loghalf'],'hi')]
    for nm,mine,lg,d in chk:
        tol=2e-9+1e-7*abs(lg)
        if d=='lo' and lg>mine+tol: flags.append((r['cmd'],r['a'],nm,mine,lg))
        if d=='hi' and lg<mine-tol: flags.append((r['cmd'],r['a'],nm,mine,lg))
    bm=max(t['net'] for t in r['th']); bl=max(t['lognet'] for t in r['th'])
    if bm<0: neg.append((r['cmd'],r['a'],bm,bl))
    for t in r['th']:
        if t['logmain']<t['main']-1e-7: flags.append((r['cmd'],r['a'],'main@%s'%t['theta'],t['main'],t['logmain']))
        if t['logrem']<t['rem']-2e-9: flags.append((r['cmd'],r['a'],'rem@%s'%t['theta'],t['rem'],t['logrem']))
        if t['lognet']>t['net']+1e-7: flags.append((r['cmd'],r['a'],'net@%s'%t['theta'],t['net'],t['lognet']))
    per.setdefault(r['cmd'],[]).append((bm,bl,r['a'],r['b'],r))
print('flags',len(flags))
for f in flags[:60]: print(f)
print('cells with my best net<0:',neg)
print('per-command min(best net): mine / log')
for c,l in sorted(per.items()):
    mi=min(l,key=lambda x:x[0]); ml=min(l,key=lambda x:x[1])
    print(c,len(l),'mine min %.6f at [%s,%s] (log there %.6f)'%(mi[0],mi[2],mi[3],mi[1]),'| log min %.6f at [%s,%s] (mine there %.6f)'%(ml[1],ml[2],ml[3],ml[0]))
# main ratio stats
import statistics
rat=[t['logmain']/t['main'] for r in rows for t in r['th']]
print('logmain/mymain: min %.4f median %.4f max %.4f'%(min(rat),statistics.median(rat),max(rat)))
dn=[bm-bl for l in per.values() for (bm,bl,_,_,_) in l]
print('mine-log best net diff: min %.6f median %.6f max %.6f'%(min(dn),statistics.median(dn),max(dn)))
from collections import Counter
print(Counter(f[2].split('@')[0] for f in flags))
for f in flags:
    if not f[2].startswith('rem'): print(f)
# rem flags: ratio mine/log, where log rem > 2e-9
rr=[(t['rem']/t['logrem'],r['cmd'],r['a'],t['theta']) for r in rows for t in r['th'] if t['logrem']>1e-6]
rr.sort(); print('rem mine/log (log>1e-6): n',len(rr),'min',rr[0],'max',rr[-1])
# cells where my best-theta net sits below log best? none; list top-5 smallest my nets
sm=sorted([(max(t['net'] for t in r['th']),r['cmd'],r['a'],r['b']) for r in rows])[:8]
print('smallest my best nets',sm)
